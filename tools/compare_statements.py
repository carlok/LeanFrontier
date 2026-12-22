#!/usr/bin/env python3
"""Check that the statement the receiver reads is the theorem Lean accepted.

The receiver reads statements from source text. The statement screen
(`screen_statements.py`) checks that each reading elaborates; it cannot tell
whether it elaborates to the accepted theorem. `lake comparator` (Lean 4.37)
can: it checks that each named theorem of a module proves exactly the statement
of a challenge file. This writes one challenge per module from the receiver's
own reading and runs comparator on it (#578).

The module's own definitions enter the challenge as holes, `signature := sorry`,
which is as far as source text goes: Lean gives a definition the section
variables its body uses, and a hole has no body. So comparator can turn down a
module with definitions of its own for a reason that is not a misreading. Such
a module is compared a second way, with the definitions it was compiled with:
Lean imports the module, elaborates the reading beside the accepted theorem, and
compares the two types. Every module has to match one way or the other.

It writes `Challenge/` and a library entry into the checkout, so it runs only on
a disposable one. Comparator needs bubblewrap, hence Linux.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path
from typing import Any

from frontier_validate import (CONJECTURE_RE, DECLARATION_NAME, IMPORT_RE, declarations, namespace_at, open_scopes, run,
                               statement_end, strip_comments)
from mathlib_release import ROOT
from screen_statements import declared_entrypoints

MODIFIERS = r"^[ \t]*(?:@\[[^\]]*\][ \t]*)?(?P<modifiers>(?:(?:noncomputable|private|protected|public)[ \t]+)*)"
OWN_DEFINITION_RE = re.compile(rf"{MODIFIERS}(?:def|abbrev)[ \t]+(?P<name>{DECLARATION_NAME})", re.MULTILINE)
OWN_TYPE_RE = re.compile(rf"{MODIFIERS}(?:structure|inductive|class|instance)\b", re.MULTILINE)
AXIOMS = ["propext", "Quot.sound", "Classical.choice"]
LIBRARY = '\n[[lean_lib]]\nname = "Challenge"\nglobs = ["Challenge.+"]\n'
AS_READ = "__as_read"
MATCHES = "every reading is the accepted theorem"
DIFFERS = "is read as another statement"
REJECTIONS = ("statement do not match", DIFFERS)
# Types are compared as terms, after giving both the same universe names. A
# `match` in a statement becomes a helper constant named after the theorem, so
# the reading's helpers are renamed too, and have to be the same definitions.
COMPARE = f"""open Lean Elab Command in
run_cmd do
  let env ← getEnv
  for accepted in [NAMES] do
    let stated := accepted.appendAfter "{AS_READ}"
    let renamed (e : Expr) : Expr := e.replace fun
      | .const name levels => if stated.isPrefixOf name then some (.const (name.replacePrefix stated accepted) levels) else none
      | _ => none
    let same (original reading : ConstantInfo) : Bool :=
      let here (e : Expr) := (renamed e).instantiateLevelParams reading.levelParams (original.levelParams.map mkLevelParam)
      original.levelParams.length == reading.levelParams.length && original.type == here reading.type
        && (reading.isTheorem || (original.value?.isSome && original.value? == reading.value?.map here))
    let some reading := env.find? stated | throwError "{{accepted}} was not stated"
    for name in stated :: reading.type.getUsedConstants.toList.filter stated.isPrefixOf do
      let some original := env.find? (name.replacePrefix stated accepted) | throwError "{{accepted}} {DIFFERS}"
      let some reading := env.find? name | throwError "{{accepted}} was not stated"
      unless same original reading do throwError "{{accepted}} {DIFFERS}"
  logInfo "{MATCHES}"
"""
# The first statement of each, altered, must be rejected: otherwise a pass means
# nothing. One control for each way of comparing.
CONTROL = "LeanFrontier.Combinatorics.CliqueCoclique"
COMPILED_CONTROL = "LeanFrontier.Algebra.LinearRecurrence.Casoratian"


def in_scope(code: str, offset: int, name: str, declaration: str) -> list[str]:
    """`declaration` in the scopes open at `offset`, as `statement_goals` rebuilds them."""
    scopes = open_scopes(code, offset)
    prefix = name.rpartition(".")[0]
    if prefix:
        scopes.append(("namespace", prefix, []))
    lines = ["set_option autoImplicit false"]
    for keyword, scope, context in scopes:
        lines += [f"{keyword} {scope}".rstrip()] if keyword else []
        lines += context
    lines.append(declaration)
    lines += [f"end {scope}".rstrip() for keyword, scope, _ in reversed(scopes) if keyword]
    return [*lines, ""]


def altered(statement: str) -> str:
    """A different statement that still elaborates."""
    return statement.replace("≤", "<", 1) if "≤" in statement else statement.replace("=", "≠", 1)


def challenge(source: str, claimed: set[str], control: bool = False) -> dict[str, Any]:
    """The challenge for one module: its text, and what comparator is to compare."""
    code = strip_comments(source)
    conjectures = {match.group(1) for match in CONJECTURE_RE.finditer(code)}
    items: list[tuple[int, list[str]]] = []
    theorems: list[str] = []
    for name, body, offset in declarations(code):
        full = f"{namespace_at(code, offset, '')}.{name}".lstrip(".")
        if full in claimed:
            statement = altered(body.strip()) if control and not theorems else body.strip()
            theorems.append(full)
            items.append((offset, in_scope(code, offset, name, f"theorem {name.rsplit('.', 1)[-1]} {statement} := by\n  sorry")))
    holes: list[str] = []
    own = bool(OWN_TYPE_RE.search(code) or conjectures)
    for match in OWN_DEFINITION_RE.finditer(code):
        name, modifiers = match.group("name"), match.group("modifiers").split()
        own = True
        end = statement_end(code, match.end())
        # Lean renames private definitions, so comparator cannot be told about them.
        if name in conjectures or "private" in modifiers or end is None:
            continue
        holes.append(f"{namespace_at(code, match.start(), '')}.{name}".lstrip("."))
        kept = "".join(f"{word} " for word in modifiers if word != "public")
        items.append((match.start(), in_scope(code, match.start(), name,
                      f"{kept}def {name.rsplit('.', 1)[-1]} {code[match.end():end].strip()} := sorry")))
    # Exactly the module's own imports: `import Mathlib` leads instance search
    # elsewhere, and comparator compares terms, not terms up to unfolding (#578).
    lines = [*(f"import {module}" for module in IMPORT_RE.findall(code)), ""]
    for _, block in sorted(items, key=lambda item: item[0]):
        lines += block
    return {"text": "\n".join(lines) + "\n", "theorems": theorems, "holes": holes, "own_definitions": own}


def beside_the_original(module: str, source: str, claimed: set[str], control: bool = False) -> tuple[str, list[str]]:
    """Lean that imports the compiled module, states each reading as
    `NAME__as_read`, and reports every one whose type is not the accepted one."""
    code = strip_comments(source)
    blocks: list[str] = []
    theorems: list[str] = []
    for name, body, offset in declarations(code):
        full = f"{namespace_at(code, offset, '')}.{name}".lstrip(".")
        if full in claimed:
            statement = altered(body.strip()) if control and not theorems else body.strip()
            theorems.append(full)
            blocks += in_scope(code, offset, name, f"theorem {name.rsplit('.', 1)[-1]}{AS_READ} {statement} := by\n  sorry")
    imports = [*IMPORT_RE.findall(code), module, "Lean.Elab.Command"]
    names = ", ".join(f"`{full}" for full in theorems)
    return "\n".join([*(f"import {item}" for item in imports), "", *blocks, COMPARE.replace("NAMES", names)]) + "\n", theorems


def outcome(code: int, report: dict[str, Any] | None) -> tuple[str, str]:
    """(outcome, detail) of one comparator run."""
    if code == 0:
        return "same", ""
    steps = (report or {}).get("report") or {}
    failed = next((name for name, step in steps.items() if isinstance(step, dict) and step.get("judgement") == "failure"), None)
    if failed is None:
        return "error", f"comparator exited {code} without naming a failed step"
    output = steps[failed].get("output") or {}
    text = (output.get("str") or {}).get("string") or "\n".join((output.get("proc") or {}).get(key) or "" for key in ("stdout", "stderr"))
    return ("different" if failed in ("compare_statements", "build_challenge") else "error"), f"{failed}: {first_error(text)}"


def first_error(text: str) -> str:
    """The first error without its file path, which could crowd out the reason."""
    errors = [line[line.index("error"):] for line in text.splitlines() if "error" in line and "build failed" not in line]
    return (errors[0] if errors else text.strip())[:300]


def compare_compiled(root: Path, short: str, text: str, timeout: int) -> tuple[str, str]:
    """(outcome, detail) of comparing beside the compiled module."""
    path = root / "Challenge" / f"{short}_compiled.lean"
    path.write_text(text, encoding="utf-8")
    result = run(["lake", "env", "lean", str(path)], root, timeout)
    # Both: a file in which Lean never reached the comparison must not pass.
    if result.returncode == 0 and MATCHES in result.stdout:
        return "same", ""
    return "different", f"compiled: {first_error(result.stdout + result.stderr)}"


def compare(root: Path, timeout: int) -> dict[str, Any]:
    claims = declared_entrypoints(root)
    sources = {}
    for path in sorted((root / "LeanFrontier").rglob("*.lean")):
        sources[path.relative_to(root).with_suffix("").as_posix().replace("/", ".")] = path.read_text(encoding="utf-8")
    lakefile = root / "lakefile.toml"
    if LIBRARY not in lakefile.read_text(encoding="utf-8"):
        lakefile.write_text(lakefile.read_text(encoding="utf-8") + LIBRARY, encoding="utf-8")
    (root / "Challenge").mkdir(exist_ok=True)
    claimed = set(claims)
    results: dict[str, dict[str, Any]] = {}
    for module, control in [*((module, False) for module in sources), (CONTROL, True)]:
        made = challenge(sources[module], claimed, control)
        if not made["theorems"]:
            continue
        short = module.removeprefix("LeanFrontier.").replace(".", "_") + ("_control" if control else "")
        (root / "Challenge" / f"{short}.lean").write_text(made["text"], encoding="utf-8")
        (root / "comparator.json").write_text(json.dumps({
            "challenge_module": f"Challenge.{short}", "solution_module": module, "theorem_names": made["theorems"],
            "definition_names": made["holes"], "permitted_axioms": AXIOMS}), encoding="utf-8")
        result = run(["lake", "comparator", "--json"], root, timeout)
        try:
            report = json.loads(result.stdout)
        except json.JSONDecodeError:
            report = None
        verdict, detail = outcome(result.returncode, report)
        if verdict == "error" and report is None:
            detail += f": {result.stderr.strip()[-300:]}"
        how = "comparator"
        if verdict == "different" and made["own_definitions"]:
            how = "compiled definitions"
            verdict, second = compare_compiled(root, short, beside_the_original(module, sources[module], claimed)[0], timeout)
            detail = f"{detail}; {second}" if second else detail
        results["control" if control else module] = {"outcome": verdict, "how": how, "theorems": len(made["theorems"]),
                                                     **({"detail": detail} if detail else {})}
        print(f"{verdict:10} {how:21} {short}", flush=True)
    text, theorems = beside_the_original(COMPILED_CONTROL, sources[COMPILED_CONTROL], claimed, control=True)
    verdict, detail = compare_compiled(root, "control", text, timeout)
    results["compiled control"] = {"outcome": verdict, "how": "compiled definitions", "theorems": len(theorems), "detail": detail}
    return {"results": results, "problems": problems(results)}


CONTROLS = ("control", "compiled control")


def problems(results: dict[str, dict[str, Any]]) -> list[str]:
    """What fails the audit."""
    found = [f"{module}: {item['outcome']}: {item.get('detail', '')}" for module, item in sorted(results.items())
             if module not in CONTROLS and item["outcome"] != "same"]
    for name in CONTROLS:
        item = results.get(name, {})
        # The control must be turned down for its statement, not for a broken file.
        if item.get("outcome") != "different" or not any(reason in item.get("detail", "") for reason in REJECTIONS):
            found.append(f"the {name} was not rejected for its altered statement: {item.get('detail') or item.get('outcome', 'never compared')}")
    return found


def summary(results: dict[str, dict[str, Any]]) -> str:
    corpus = [item for module, item in results.items() if module not in CONTROLS]
    lines = []
    for verdict in ("same", "different", "error"):
        for how in ("comparator", "compiled definitions"):
            group = [item for item in corpus if (item["outcome"], item["how"]) == (verdict, how)]
            if group or verdict == "same":
                lines.append(f"{verdict}, by {how}: {len(group)} modules, {sum(item['theorems'] for item in group)} theorems")
    return "\n".join(lines)


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--report", type=Path)
    parser.add_argument("--timeout", type=int, default=900, help="seconds per module")
    parser.add_argument("--disposable-checkout", action="store_true", help="required: the checkout is written to")
    args = parser.parse_args(argv)
    if not args.disposable_checkout:
        parser.error("this writes Challenge/ and lakefile.toml; pass --disposable-checkout on a throwaway checkout")
    report = compare(args.root, args.timeout)
    if args.report:
        args.report.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    print(summary(report["results"]))
    for problem in report["problems"]:
        print(f"::error::{problem}")
    return 1 if report["problems"] else 0


if __name__ == "__main__":
    sys.exit(main())
