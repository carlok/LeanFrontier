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
variables its body uses, and a hole has no body. A module with definitions of
its own may therefore fail to compare for a reason that is not a misreading. It
is reported as "not comparable". Everything else has to match.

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
# Its first statement, altered, must be rejected: otherwise a pass means nothing.
CONTROL = "LeanFrontier.Combinatorics.CliqueCoclique"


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


def outcome(code: int, report: dict[str, Any] | None, own_definitions: bool) -> tuple[str, str]:
    """(outcome, detail) of one comparator run."""
    if code == 0:
        return "same", ""
    steps = (report or {}).get("report") or {}
    failed = next((name for name, step in steps.items() if isinstance(step, dict) and step.get("judgement") == "failure"), None)
    if failed is None:
        return "error", f"comparator exited {code} without naming a failed step"
    output = steps[failed].get("output") or {}
    text = (output.get("str") or {}).get("string") or "\n".join((output.get("proc") or {}).get(key) or "" for key in ("stdout", "stderr"))
    errors = [line for line in text.splitlines() if "error:" in line and "build failed" not in line]
    detail = f"{failed}: {(errors[0] if errors else text.strip())[:300]}"
    if failed not in ("compare_statements", "build_challenge"):
        return "error", detail
    return ("not comparable" if own_definitions else "different"), detail


def compare(root: Path, timeout: int) -> dict[str, Any]:
    claims = declared_entrypoints(root)
    sources = {}
    for path in sorted((root / "LeanFrontier").rglob("*.lean")):
        sources[path.relative_to(root).with_suffix("").as_posix().replace("/", ".")] = path.read_text(encoding="utf-8")
    jobs = [(module, False) for module in sources] + [(CONTROL, True)]
    lakefile = root / "lakefile.toml"
    if LIBRARY not in lakefile.read_text(encoding="utf-8"):
        lakefile.write_text(lakefile.read_text(encoding="utf-8") + LIBRARY, encoding="utf-8")
    (root / "Challenge").mkdir(exist_ok=True)
    results: dict[str, dict[str, Any]] = {}
    for module, control in jobs:
        made = challenge(sources[module], set(claims), control)
        if not made["theorems"]:
            continue
        short = module.removeprefix("LeanFrontier.").replace(".", "_") + ("_control" if control else "")
        (root / "Challenge" / f"{short}.lean").write_text(made["text"], encoding="utf-8")
        config = root / "comparator.json"
        config.write_text(json.dumps({"challenge_module": f"Challenge.{short}", "solution_module": module,
                                      "theorem_names": made["theorems"], "definition_names": made["holes"],
                                      "permitted_axioms": AXIOMS}), encoding="utf-8")
        result = run(["lake", "comparator", "--json"], root, timeout)
        try:
            report = json.loads(result.stdout)
        except json.JSONDecodeError:
            report = None
        verdict, detail = outcome(result.returncode, report, made["own_definitions"])
        if verdict == "error" and report is None:
            detail += f": {result.stderr.strip()[-300:]}"
        results["control" if control else module] = {"outcome": verdict, "theorems": len(made["theorems"]),
                                                     "holes": len(made["holes"]), **({"detail": detail} if detail else {})}
        print(f"{verdict:15} {short}", flush=True)
    return {"results": results, "problems": problems(results)}


def problems(results: dict[str, dict[str, Any]]) -> list[str]:
    """What fails the audit."""
    found = [f"{module}: {item['outcome']}: {item.get('detail', '')}" for module, item in sorted(results.items())
             if module != "control" and item["outcome"] in ("different", "error")]
    if results.get("control", {}).get("outcome") != "different":
        found.append("the control was not rejected: comparator accepted, or never compared, an altered statement")
    return found


def summary(results: dict[str, dict[str, Any]]) -> str:
    corpus = {module: item for module, item in results.items() if module != "control"}
    lines = []
    for name in ("same", "different", "error", "not comparable"):
        group = [item for item in corpus.values() if item["outcome"] == name]
        lines.append(f"{name}: {len(group)} modules, {sum(item['theorems'] for item in group)} theorems")
    lines += [f"  not comparable: {module} ({item['detail'].split(':', 1)[0]})"
              for module, item in sorted(corpus.items()) if item["outcome"] == "not comparable"]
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
