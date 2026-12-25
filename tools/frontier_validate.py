#!/usr/bin/env python3
"""Deterministic validator for one LeanFrontier submission bundle.

This module deliberately has no third-party dependencies. It is invoked by the
local wrapper and by the GitHub receiver using a trusted checkout of this file.
"""

from __future__ import annotations

import argparse
import contextlib
import json
import os
import re
import signal
import subprocess
import tempfile
import time
import hashlib
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Iterable

from mathlib_release import DEFAULT_POLICY as DEFAULT_MATHLIB_RELEASE, ReleasePolicyError, load_release_policy


ROOT = Path(__file__).resolve().parents[1]
SCRATCH = Path("/tmp/leanfrontier")
DEFAULT_LIMITS = ROOT / "policy" / "limits.json"
DEFAULT_AXIOMS = ROOT / "policy" / "axioms.json"
DEFAULT_TRIVIALITY = ROOT / "policy" / "triviality.json"
DEFAULT_CONJECTURE = ROOT / "policy" / "conjecture.json"
SUBMISSION_RE = re.compile(r"^Submissions/([a-z0-9][a-z0-9-]{2,63})\.json$")
# At least two components after the ownership prefix: one mathematical
# namespace and the declaration itself. `LeanFrontier.tentMap` would land in the
# root namespace once the prefix is removed, and leaves the next submission in
# the same area no name to use.
ENTRYPOINT_RE = re.compile(r"^LeanFrontier(?:\.[A-Za-z_][A-Za-z0-9_']*){2,}$")
# Code that runs when a module is built or imported. Consumers build
# LeanFrontier from source and import it, so either is code execution on their
# machine: an `initialize` block ran arbitrary IO in a file that merely imported
# its module. Attributes are matched only inside `@[...]` or `attribute [...]`,
# where `init` cannot be an ordinary identifier.
FORBIDDEN_SECURITY = re.compile(
    r"\b(?:unsafe|run_tac|run_cmd|run_elab|run_meta|elab|elab_rules|macro|macro_rules|syntax"
    r"|declare_syntax_cat|simproc|dsimproc|initialize|builtin_initialize|implemented_by|extern)\b"
    r"|#(?:eval|print|reduce|check|guard)"
    r"|(?:@|\battribute\s*)\[[^\]]*\b(?:init|builtin_init)\b",
    re.MULTILINE,
)
SORRY_RE = re.compile(r"\b(?:sorry|sorryAx)\b")
AXIOM_RE = re.compile(r"\baxiom\b")
# A declaration name may be dotted (`theorem OrientedNode.pairwiseCoprime`) and
# may end in a prime, which `\b` would cut off.
DECLARATION_NAME = r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*(?![A-Za-z0-9_'.])"
DECL_HEAD_RE = re.compile(rf"\b(?:theorem|lemma)\s+({DECLARATION_NAME})")
# Where a statement can end and its proof begin: `:=`, `where`, or the first
# equation of a proof by pattern matching (`| 0 => ...`, with no `:=` at all).
# Brackets are tracked so `(n := 3)` and `⟨_, _⟩` do not count.
STATEMENT_STOP_RE = re.compile(r":=|(?<![\w.'])(?:where|have|let)(?![\w'])|\n[ \t]*\|[^\n]*=>|[()\[\]{}⟨⟩]")
OPENERS, CLOSERS = "([{⟨", ")]}⟩"


def statement_end(code: str, start: int) -> int | None:
    """Index where the statement starting at `start` ends, or None.

    Matching only `:=` dropped pattern-matching theorems from every textual
    check and the baseline probes, and let the theorem before them swallow
    their text. Ending at any `| ... =>` line instead cut statements that
    contain a `match` (stern-brocot-regular-continued-fraction, #479). Lean
    reads alternatives that directly follow `with` or `fun` as belonging to
    that term, and every later one too, so this does the same.
    """
    depth = 0
    in_term_alternatives = False
    # A `have`/`let` inside the statement owns the next `:=` (stern-brocot
    # statements bind `have p := pair path; ...`).
    bindings = 0
    for stop in STATEMENT_STOP_RE.finditer(code, start):
        token = stop.group(0)
        if token in ("have", "let"):
            bindings += 0 if depth else 1
            continue
        if token == ":=" and bindings and not depth:
            bindings -= 1
            continue
        if token in OPENERS:
            depth += 1
        elif token in CLOSERS:
            depth = max(depth - 1, 0)
        elif depth:
            continue
        elif token.lstrip().startswith("|"):
            if in_term_alternatives:
                continue
            if re.search(r"(?<![\w.'])(?:with|fun)$", code[start:stop.start()].rstrip()):
                in_term_alternatives = True
                continue
            return stop.start()
        else:
            return stop.start()
    return None


def declarations(code: str) -> list[tuple[str, str, int]]:
    """(name, statement, offset) for every theorem and lemma in comment-free code."""
    found: list[tuple[str, str, int]] = []
    resume = 0
    for head in DECL_HEAD_RE.finditer(code):
        if head.start() < resume:
            continue
        end = statement_end(code, head.end())
        if end is None:
            continue
        found.append((head.group(1), code[head.end():end].rstrip(), head.start()))
        resume = end
    return found
# A conjecture is `def NAME : Prop := <proposition>`. The right-hand side runs
# until the next thing that can start a top-level declaration; an extraction
# that gets this wrong yields an unusable probe, which is reported as
# inconclusive rather than as a rejection.
CONJECTURE_RE = re.compile(
    r"^[ \t]*(?:public[ \t]+)?def[ \t]+([A-Za-z_][A-Za-z0-9_']*)[ \t]*:[ \t]*Prop[ \t]*:=(?P<body>.*?)"
    r"(?=^[ \t]*(?:@\[|theorem|lemma|def|abbrev|opaque|structure|class|inductive|instance|namespace|end|open|section|variable"
    r"|public|private|protected|noncomputable|example|set_option|attribute|local|universe)\b|\Z)",
    re.DOTALL | re.M,
)
# `theorem c_holds : ConjectureName := ...` is how the contract says a
# conjecture is resolved, so resolution is detectable from the source text.
# Lean style puts a long qualified type on the next line, which is how the
# first real resolution (#319) was written, so the gaps may span lines.
RESOLUTION_RE = re.compile(
    rf"^[ \t]*(?:(?:public|private|protected)[ \t]+)?theorem[ \t]+{DECLARATION_NAME}\s*:\s*([A-Za-z_][A-Za-z0-9_.']*)\s*:=",
    re.M,
)
DECLARATION_RE = re.compile(r"\b(?:theorem|lemma|def|abbrev|opaque|structure|class|inductive|instance)\b")
NAMESPACE_RE = re.compile(r"^\s*namespace\s+([A-Za-z_][A-Za-z0-9_.']*)\s*$")
END_RE = re.compile(r"^\s*end(?:\s+[A-Za-z_][A-Za-z0-9_.']*)?\s*$")
PUBLIC_DECLARATION_RE = re.compile(r"^\s*(?:public\s+)?(?:theorem|lemma|def|abbrev|opaque|structure|class|inductive)\s+([A-Za-z_][A-Za-z0-9_']*)\b")
DIRECT_ALIAS_RE = re.compile(r"^\s*(?:def|abbrev)\s+[A-Za-z_][A-Za-z0-9_']*\s*:=\s*[A-Za-z_][A-Za-z0-9_.']*\s*$")


@dataclass
class Diagnostic:
    code: str
    message: str
    path: str | None = None

    def json(self) -> dict[str, str]:
        result = {"code": self.code, "message": self.message}
        if self.path:
            result["path"] = self.path
        return result


@dataclass
class Report:
    started_at: float = field(default_factory=time.time)
    diagnostics: list[Diagnostic] = field(default_factory=list)
    observations: dict[str, Any] = field(default_factory=dict)

    def reject(self, code: str, message: str, path: str | None = None) -> None:
        self.diagnostics.append(Diagnostic(code, message, path))

    @property
    def accepted(self) -> bool:
        return not self.diagnostics

    def json(self) -> dict[str, Any]:
        return {
            "protocol_version": "0.1",
            "accepted": self.accepted,
            "diagnostics": [item.json() for item in self.diagnostics],
            "observed": self.observations,
            "duration_seconds": round(time.time() - self.started_at, 3),
        }


def load_json(path: Path) -> Any:
    with path.open(encoding="utf-8") as handle:
        return json.load(handle)


ALWAYS_IGNORED = frozenset({".git", ".lake", ".frontier", "__pycache__"})


def ignored_names(trusted: Path | None) -> frozenset[str]:
    """Names the repository itself declares uninteresting, plus the always-ignored.

    A submitter following README instructions runs the receiver in a working
    tree, where `.DS_Store` and the `coverage.xml` the documented test command
    writes would otherwise be reported as path policy violations — findings CI
    never produces, since it validates a clean checkout. Reading `.gitignore`
    keeps one source of truth instead of a second hardcoded list that drifts.

    Read from the trusted tree, never the candidate: a submission that could
    extend this set could hide files from the receiver. Only plain names are
    honoured; globs and negations are left to git.
    """
    if trusted is None:
        return ALWAYS_IGNORED
    try:
        lines = (trusted / ".gitignore").read_text(encoding="utf-8").splitlines()
    except OSError:
        return ALWAYS_IGNORED
    plain = {
        entry.rstrip("/")
        for line in lines
        if (entry := line.strip()) and not entry.startswith(("#", "!"))
        and not any(character in entry for character in "*?[]/")
    }
    plain |= {
        entry.rstrip("/")
        for line in lines
        if (entry := line.strip()) and entry.endswith("/") and entry.count("/") == 1
        and not any(character in entry for character in "*?[]!#")
    }
    return ALWAYS_IGNORED | frozenset(plain)


def tree_files(root: Path, ignored: frozenset[str] = ALWAYS_IGNORED) -> dict[str, Path]:
    result: dict[str, Path] = {}
    for directory, names, files in os.walk(root, followlinks=False):
        names[:] = [name for name in names if name not in ignored]
        directory_path = Path(directory)
        for name in files:
            if name in ignored:
                continue
            path = directory_path / name
            relative = path.relative_to(root).as_posix()
            result[relative] = path
    return result


def content_changed(left: Path | None, right: Path | None) -> bool:
    if left is None or right is None:
        return True
    if left.is_symlink() or right.is_symlink():
        return True
    return left.read_bytes() != right.read_bytes()


def changed_paths(base: Path | None, candidate: Path) -> tuple[dict[str, Path | None], dict[str, Path]]:
    ignored = ignored_names(base)
    before = tree_files(base, ignored) if base else {}
    after = tree_files(candidate, ignored)
    changed = {
        name: after.get(name)
        for name in sorted(set(before) | set(after))
        if content_changed(before.get(name), after.get(name))
    }
    return changed, before


def is_allowed_path(path: str) -> bool:
    return path.startswith("LeanFrontier/") or SUBMISSION_RE.fullmatch(path) is not None


def is_documentation_path(path: str) -> bool:
    """Prose a contribution may propose on its own, with no Lean and no claim.

    Markdown under `docs/` only. `docs/catalogue/` is generated from the corpus
    and `docs/website/` is deployed to GitHub Pages, so neither is prose a
    submitter may edit: a change there would publish under the project's name.
    """
    return (
        path.startswith("docs/")
        and path.endswith(".md")
        and not path.startswith("docs/catalogue/")
        and not path.startswith("docs/website/")
    )


def line_count(path: Path) -> int:
    try:
        return path.read_text(encoding="utf-8").count("\n") + 1
    except UnicodeDecodeError:
        return 0


def validate_metadata(record: Any, submission_id: str, limits: dict[str, Any], mathlib_release: dict[str, str], report: Report, path: str) -> None:
    if not isinstance(record, dict):
        report.reject("SCHEMA_INVALID", "submission record must be a JSON object", path)
        return
    required = {
        "protocol_version", "submission_id", "producer", "origin_mode", "statement_origin",
        "proof_origin", "entrypoints", "base_mathlib_revision", "source_context",
    }
    # Optional keys are enumerated here rather than inferred: an unrecognised
    # key stays a rejection, so a producer cannot smuggle metadata past the
    # receiver by inventing a field name.
    optional = {"launcher_arm"}
    unknown = set(record) - required - optional
    missing = required - set(record)
    if missing or unknown:
        report.reject("SCHEMA_INVALID", f"record keys mismatch; missing={sorted(missing)}, unknown={sorted(unknown)}", path)
    arm = record.get("launcher_arm")
    if "launcher_arm" in record and arm not in {"A", "B", None}:
        report.reject("SCHEMA_INVALID", f"launcher_arm must be \"A\", \"B\" or null, not {arm!r}", path)
    if record.get("protocol_version") != "0.1":
        report.reject("SCHEMA_INVALID", "protocol_version must be '0.1'", path)
    if record.get("submission_id") != submission_id:
        report.reject("SCHEMA_INVALID", "submission_id must match the file name", path)
    producer = record.get("producer")
    if not isinstance(producer, dict) or set(producer) != {"type", "model", "agent"}:
        report.reject("SCHEMA_INVALID", "producer requires exactly type, model, and agent", path)
    elif producer.get("type") not in {"llm", "autonomous_agent", "hybrid", "other"}:
        report.reject("SCHEMA_INVALID", "producer.type is invalid", path)
    if record.get("origin_mode") not in {"mathlib_extension", "target_driven", "autonomous_discovery"}:
        report.reject("SCHEMA_INVALID", "origin_mode is invalid", path)
    for key in ("statement_origin", "proof_origin"):
        if record.get(key) not in {"machine", "human", "mixed", "unknown"}:
            report.reject("SCHEMA_INVALID", f"{key} is invalid", path)
    entrypoints = record.get("entrypoints")
    if not isinstance(entrypoints, list) or not entrypoints or len(entrypoints) > limits["max_public_entrypoints"]:
        report.reject("SCHEMA_INVALID", "entrypoints must be a nonempty bounded list", path)
    elif len(entrypoints) != len(set(entrypoints)) or any(not isinstance(item, str) or not ENTRYPOINT_RE.fullmatch(item) for item in entrypoints):
        report.reject(
            "SCHEMA_INVALID",
            "entrypoints must be unique names of the form LeanFrontier.<Namespace>.<declaration>",
            path,
        )
    elif any(len(item) > limits["max_identifier_length"] for item in entrypoints):
        report.reject(
            "SCHEMA_INVALID",
            f"an entrypoint name exceeds {limits['max_identifier_length']} characters",
            path,
        )
    # Name both revisions: after an upgrade every open claim fails here, and the
    # bare "must match" sent three of them (#558-#560) to the maintainers.
    if record.get("base_mathlib_revision") != mathlib_release["mathlib_revision"]:
        report.reject(
            "SCHEMA_INVALID",
            f"base_mathlib_revision is {json.dumps(record.get('base_mathlib_revision'))}, but the active Mathlib "
            f"revision is {json.dumps(mathlib_release['mathlib_revision'])} (policy/mathlib-release.json): "
            "set it to that value and revalidate",
            path,
        )
    context = record.get("source_context")
    if context is not None and (not isinstance(context, str) or len(context) > 4096):
        report.reject("SCHEMA_INVALID", "source_context must be null or a short string", path)


def strip_comments(source: str) -> str:
    """Blank Lean comments, keeping offsets, before the source-policy scans.

    A module docstring that merely mentions `axiom` or `sorry` is prose, not a
    trust escape, and the kernel audit is what actually decides the axiom
    closure. Nested `/- -/` is Lean's rule; `--` runs to end of line.
    """
    result: list[str] = []
    depth = 0
    index = 0
    while index < len(source):
        character = source[index]
        if depth:
            if source.startswith("/-", index):
                depth += 1
                result.append("  ")
                index += 2
                continue
            if source.startswith("-/", index):
                depth -= 1
                result.append("  ")
                index += 2
                continue
            result.append("\n" if character == "\n" else " ")
            index += 1
            continue
        if source.startswith("/-", index):
            depth = 1
            result.append("  ")
            index += 2
            continue
        if source.startswith("--", index):
            end = source.find("\n", index)
            end = len(source) if end < 0 else end
            result.append(" " * (end - index))
            index = end
            continue
        result.append(character)
        index += 1
    return "".join(result)


def normalized_statement(text: str) -> str:
    """Literal skeleton of a statement, used by the family detector.

    Whitespace is removed before numerals are, so a numeral written against an
    identifier keeps its identity: `lucas 0 = 2` normalizes to `lucas0=#`, not
    `lucas#=#`. Base cases of a recursion therefore do not collapse into one
    family with each other, while `n + 1 = 1 + n` and `n + 2 = 2 + n` still do.
    That is the behaviour we want and it is easy to break by reordering these
    two substitutions, so `test_base_cases_are_not_a_family` pins it.
    """
    text = re.sub(r"--.*$", "", text, flags=re.MULTILINE)
    text = re.sub(r"\s+", "", text)
    text = re.sub(r"\b(?:theorem|lemma)[A-Za-z_][A-Za-z0-9_']*", "", text)
    text = re.sub(r"\([A-Za-z_][A-Za-z0-9_']*:[^)]+\)", "(_)", text)
    text = re.sub(r"\b\d+\b", "#", text)
    return text


def proposition_shape(statement: str) -> str:
    """Cheap deterministic canonicalization for the intentionally limited v1 fragment."""
    compact = normalized_statement(statement)
    # Bound variables are semantically irrelevant to the v1 family detector.
    compact = re.sub(r"\b[A-Z][A-Za-z0-9_']*\b", "P", compact)
    for connective in ("∧", "∨"):
        if connective in compact:
            pieces = [piece.strip("()") for piece in compact.split(connective)]
            compact = connective.join(sorted(pieces))
    return compact.replace("True", "⊤").replace("False", "⊥")


def declared_statements(path: Path) -> list[tuple[str, str]]:
    """Every stated proposition in a module, theorem or conjecture.

    A conjecture's body is rendered as `: <proposition>` so it has the same
    shape as a theorem's, which lets one probe, one skeleton normalizer and one
    family counter serve both. A sweep of near-identical conjectures is a
    degenerate family for the same reason a sweep of theorems is.
    """
    try:
        source = path.read_text(encoding="utf-8")
    except UnicodeDecodeError:
        return []
    # Prose that happens to contain `theorem` is not a declaration.
    code = strip_comments(source)
    found = [(name, body) for name, body, _ in declarations(code)]
    found += [(match.group(1), ": " + match.group("body").strip())
              for match in CONJECTURE_RE.finditer(code)]
    return found


# `noncomputable section`, and in Lean's module system `public section` or
# `@[expose] public section`, open a section like a bare `section`: missed, its
# `end` closed the enclosing namespace instead.
SCOPE_RE = re.compile(
    r"^(?:@\[[^\]]*\][ \t]*)?(?:(?:public|noncomputable)[ \t]+)*"
    r"(namespace|section|end)\b[ \t]*([A-Za-z_][A-Za-z0-9_.']*)?[ \t]*$",
    re.MULTILINE)
# `open`, `variable` and local notation lines, with indented continuation
# lines, which last until the `end` of the section or namespace they appear in.
CONTEXT_LINE_RE = re.compile(
    r"^(?:open|variable|local[ \t]+(?:notation|infixl?|infixr|prefix|postfix))\b[^\n]*(?:\n[ \t]+\S[^\n]*)*",
    re.MULTILINE)
# A file that starts with `module` imports with `public import`, `meta import`
# or `import all` (#558): read as plain `import`, its corpus imports were lost.
IMPORT_RE = re.compile(r"^(?:public[ \t]+)?(?:meta[ \t]+)?import[ \t]+(?:all[ \t]+)?(\S+)[ \t]*$", re.MULTILINE)


def namespace_at(code: str, position: int, default: str = "LeanFrontier") -> str:
    """The namespace open at `position`. A module may close one namespace and
    open another, as the curvature-centre bridge does for its Ford-circle half."""
    scopes: list[tuple[str, str]] = []
    for match in SCOPE_RE.finditer(code, 0, position):
        keyword, name = match.group(1), match.group(2) or ""
        if keyword == "end":
            if scopes:
                scopes.pop()
        else:
            scopes.append((keyword, name))
    names = [name for keyword, name in scopes if keyword == "namespace" and name]
    return ".".join(names) if names else default


def statement_goals(path: Path) -> dict[str, tuple[str, tuple[str, str]]]:
    """Per full name (namespace and declared name): its statement and the
    context to state it in.

    A statement is written inside its module's namespace and `open`s, and the
    project builds with `autoImplicit false`. Stated bare, `furstenbergTopology`
    does not resolve, and Lean's default auto-bound implicits turn every such
    name into a variable: the probes were proving a more general statement
    than the one submitted, which almost never closes. The context is
    (header, footer) around an `example`.
    """
    try:
        code = strip_comments(path.read_text(encoding="utf-8"))
    except UnicodeDecodeError:
        return {}
    found = [(name, body, offset) for name, body, offset in declarations(code)]
    found += [(match.group(1), ": " + match.group("body").strip(), match.start())
              for match in CONJECTURE_RE.finditer(code)]
    # The module's own imports, not the whole corpus: corpus namespaces such as
    # `LeanFrontier.Polynomial` would otherwise capture `open Polynomial`
    # written inside `namespace LeanFrontier.Horadam`, as they never did for
    # the author.
    imports = "".join(f"import {module}\n" for module in IMPORT_RE.findall(code) if module != "Mathlib")
    goals: dict[str, tuple[str, tuple[str, str]]] = {}
    for name, body, offset in found:
        scopes = open_scopes(code, offset)
        # `theorem OrientedNode.pairwiseCoprime` also sees names in OrientedNode.
        prefix = name.rpartition(".")[0]
        if prefix:
            scopes.append(("namespace", prefix, []))
        header = imports + "set_option autoImplicit false\n"
        for keyword, scope, lines in scopes:
            header += f"{keyword} {scope}".rstrip() + "\n" if keyword else ""
            header += "".join(f"{line}\n" for line in lines)
        footer = "".join(f"end {scope}".rstrip() + "\n" for keyword, scope, _ in reversed(scopes) if keyword)
        goals[f"{namespace_at(code, offset, '')}.{name}".lstrip(".")] = (body, (header, footer))
    return goals


def open_scopes(code: str, position: int) -> list[tuple[str, str, list[str]]]:
    """The namespaces and sections open at `position`, outermost first, each
    with the `open`, `variable` and notation lines written in it, in source
    order. Order matters: `open scoped EuclideanGeometry` written before
    `namespace LeanFrontier.EuclideanGeometry` opens Mathlib's namespace; the
    same line inside it would open the corpus's."""
    events = sorted([(match.start(), "scope", match) for match in SCOPE_RE.finditer(code, 0, position)]
                    + [(match.start(), "line", match) for match in CONTEXT_LINE_RE.finditer(code, 0, position)],
                    key=lambda event: event[0])
    scopes: list[tuple[str, str, list[str]]] = [("", "", [])]
    for _, kind, match in events:
        if kind == "line":
            line = match.group(0).rstrip()
            if not line.endswith(" in"):
                scopes[-1][2].append(line)
        elif match.group(1) == "end":
            if len(scopes) > 1:
                scopes.pop()
        else:
            scopes.append((match.group(1), match.group(2) or "", []))
    return scopes


DEFAULT_PROBE_CONTEXT = ("import LeanFrontier\nset_option autoImplicit false\n", "")


def probe_source(goal: str, tactic: str, context: tuple[str, str] = DEFAULT_PROBE_CONTEXT) -> str:
    """Mathlib, then the context's imports (the module's own, or the corpus)."""
    header, footer = context
    return f"import Mathlib\n{header}example {goal.strip()} := by\n  {tactic}\n{footer}"


def declared_conjectures(path: Path) -> set[str]:
    try:
        source = path.read_text(encoding="utf-8")
    except UnicodeDecodeError:
        return set()
    return {match.group(1) for match in CONJECTURE_RE.finditer(strip_comments(source))}


def entrypoint_kinds(candidate: Path, modules: list[str], entrypoints: list[str]) -> dict[str, str]:
    """Textual kind per entrypoint, for checks that run before the Lean audit."""
    conjectures: set[str] = set()
    for module in modules:
        path = candidate / (module.replace(".", "/") + ".lean")
        if path.exists():
            conjectures |= declared_conjectures(path)
    return {
        entrypoint: "conjecture" if entrypoint.rsplit(".", 1)[-1] in conjectures else "theorem"
        for entrypoint in entrypoints
    }


def static_preflight(base: Path | None, candidate: Path, limits: dict[str, Any], mathlib_release: dict[str, str], triviality: dict[str, Any], report: Report) -> tuple[dict[str, Path | None], dict[str, Any] | None]:
    changed, before = changed_paths(base, candidate)
    corpus = corpus_skeletons(base)
    report.observations["changed_files"] = sorted(changed)
    # A documentation proposal: prose, no Lean, no claim, nothing to build. It
    # is admitted by the same trusted receiver as everything else, and merged by
    # a human like every other change that is not an ordinary submission.
    if changed and all(path is not None and is_documentation_path(relative) for relative, path in changed.items()):
        oversized = [relative for relative, path in changed.items() if path is not None and path.stat().st_size > limits["max_individual_file_bytes"]]
        for relative in oversized:
            report.reject("RESOURCE_LIMIT_EXCEEDED", "individual file exceeds policy limit", relative)
        report.observations["docs_only"] = not oversized
        return {}, None
    if len(changed) > limits["max_changed_files"]:
        report.reject("RESOURCE_LIMIT_EXCEEDED", "too many changed files")
    changed_bytes = 0
    lean_bytes = 0
    added_lines = 0
    declarations = 0
    metadata: dict[str, Any] | None = None
    submission_paths: list[tuple[str, str]] = []
    seen_shapes: dict[str, str] = {}
    skeleton_counts: dict[str, int] = {}
    for relative, path in changed.items():
        if not is_allowed_path(relative):
            report.reject("PATH_POLICY_VIOLATION", "ordinary submissions may only change LeanFrontier/ and one submission record", relative)
        if path is None:
            report.reject("PATH_POLICY_VIOLATION", "ordinary submissions may not delete files", relative)
            continue
        if relative in before:
            # Accepted results were protected by name only: redefining what an
            # accepted theorem depends on kept its name compiling while changing
            # what it says. Editing an existing module is maintenance work.
            report.reject("PATH_POLICY_VIOLATION", "ordinary submissions may only add new files; changing an existing one is maintenance work", relative)
        if path.is_symlink():
            report.reject("SECURITY_POLICY_VIOLATION", "symlinks are not permitted", relative)
            continue
        size = path.stat().st_size
        changed_bytes += size
        if size > limits["max_individual_file_bytes"]:
            report.reject("RESOURCE_LIMIT_EXCEEDED", "individual file exceeds policy limit", relative)
        if relative.endswith(".lean"):
            lean_bytes += size
            added_lines += line_count(path)
            try:
                source = path.read_text(encoding="utf-8")
            except UnicodeDecodeError:
                report.reject("SECURITY_POLICY_VIOLATION", "Lean source must be UTF-8 text", relative)
                continue
            code = strip_comments(source)
            if SORRY_RE.search(code):
                report.reject("SORRY_DETECTED", "sorry or sorryAx is prohibited", relative)
            if AXIOM_RE.search(code):
                report.reject("UNAUTHORIZED_AXIOM", "axiom declarations are prohibited", relative)
            if FORBIDDEN_SECURITY.search(code):
                report.reject("SECURITY_POLICY_VIOLATION", "metaprogramming or command execution is prohibited in submissions", relative)
            declarations += len(DECLARATION_RE.findall(code))
            for _, statement in declared_statements(path):
                shape = proposition_shape(statement)
                skeleton_counts[normalized_statement(statement)] = skeleton_counts.get(normalized_statement(statement), 0) + 1
                if shape in seen_shapes:
                    report.reject("DUPLICATE_STATEMENT", f"same normalized statement as {seen_shapes[shape]}", relative)
                else:
                    seen_shapes[shape] = relative
                if re.search(r"\bTrue\b|\bFalse\b", statement) or re.search(r"\b([A-Za-z_][A-Za-z0-9_']*)\s*→\s*\1\b", statement):
                    report.reject("TRIVIAL_BASELINE_RESULT", "statement has an obvious tautological collapse", relative)
        match = SUBMISSION_RE.fullmatch(relative)
        if match:
            submission_paths.append((relative, match.group(1)))
            if relative in before:
                report.reject("PATH_POLICY_VIOLATION", "submission claim must be newly added", relative)
            try:
                parsed = load_json(path)
            except (OSError, json.JSONDecodeError) as error:
                report.reject("SCHEMA_INVALID", f"invalid JSON: {error}", relative)
            else:
                validate_metadata(parsed, match.group(1), limits, mathlib_release, report, relative)
                metadata = parsed if isinstance(parsed, dict) else None
    if len(submission_paths) != 1:
        report.reject("SCHEMA_INVALID", "exactly one newly added Submissions/<id>.json record is required")
    if changed_bytes > limits["max_total_changed_bytes"] or lean_bytes > limits["max_lean_source_bytes"] or added_lines > limits["max_added_lines"]:
        report.reject("RESOURCE_LIMIT_EXCEEDED", "submission exceeds aggregate byte or line limits")
    if declarations > limits["max_declarations"]:
        report.reject("RESOURCE_LIMIT_EXCEEDED", "submission exceeds the declaration limit")
    threshold = triviality["family_threshold"]
    for skeleton, count in skeleton_counts.items():
        accepted = corpus.get(skeleton, 0)
        if count + accepted >= threshold:
            already = f", {accepted} of them already accepted" if accepted else ""
            report.reject(
                "DEGENERATE_THEOREM_FAMILY",
                f"{count + accepted} declarations share one literal-normalized skeleton{already}",
            )
    report.observations.update({"changed_bytes": changed_bytes, "lean_source_bytes": lean_bytes, "added_lines": added_lines, "new_declarations": declarations})
    return changed, metadata


def corpus_skeletons(base: Path | None) -> dict[str, int]:
    """Literal-normalized statement skeletons already in the accepted corpus.

    The family detector counted only within one submission, so a producer could
    land two members of a permuted family now and the rest later: the counter
    reset each time and the threshold never fired. Exact-digest duplicate
    detection does not cover the gap either, since family members differ by
    construction. Counting candidates against the corpus closes it.
    """
    result: dict[str, int] = {}
    if base is None:
        return result
    for path in sorted((base / "LeanFrontier").rglob("*.lean")):
        for _, statement in declared_statements(path):
            skeleton = normalized_statement(statement)
            result[skeleton] = result.get(skeleton, 0) + 1
    return result


def accepted_entrypoints(base: Path | None) -> set[str]:
    """Entrypoints every already-merged submission record declares.

    An ordinary submission may modify source below `LeanFrontier/`, including a
    module that somebody else's accepted submission owns. Nothing else in the
    receiver notices when that removes a result the corpus already promised.
    """
    result: set[str] = set()
    if base is None:
        return result
    for path in sorted((base / "Submissions").glob("*.json")):
        try:
            record = load_json(path)
        except (OSError, json.JSONDecodeError):
            continue
        if isinstance(record, dict):
            result.update(item for item in record.get("entrypoints", []) if isinstance(item, str))
    return result


def corpus_regressions(accepted: set[str], findings: dict[str, Any]) -> list[str]:
    """Accepted entrypoints the candidate no longer exposes."""
    return sorted(accepted - set(findings))


def regression_message(regressions: list[str], shown: int = 5) -> str:
    """Name a few, but always state the total.

    A submitter who fixes only the names printed would otherwise resubmit and
    fail again on the ones elided.
    """
    head = regressions[:shown]
    remainder = len(regressions) - len(head)
    elided = f", and {remainder} more" if remainder else ""
    return f"{len(regressions)} accepted entrypoints are no longer present: {head}{elided}"


def submitted_modules(paths: Iterable[str]) -> list[str]:
    """Only the subject modules this submission adds or changes."""
    return sorted(
        path[:-5].replace("/", ".")
        for path in paths
        if path.startswith("LeanFrontier/") and path.endswith(".lean")
    )


def modules_for(candidate: Path, paths: Iterable[str]) -> list[str]:
    """Every subject module in the tree, not only the ones this submission touched.

    The duplicate and corpus-regression comparisons need the accepted corpus in
    the audit environment. Reading it from the umbrella looked equivalent and is
    not: the umbrella is post-merge generated output that arrives in its own
    later pull request, so a submission validated between a merge and that sync
    sees a corpus missing whatever landed most recently, and is rejected for
    removing declarations it never touched. Walking the tree has no such window.
    """
    modules = {
        path.relative_to(candidate).with_suffix("").as_posix().replace("/", ".")
        for path in sorted((candidate / "LeanFrontier").rglob("*.lean"))
    }
    modules.update(
        path[:-5].replace("/", ".")
        for path in paths
        if path.startswith("LeanFrontier/") and path.endswith(".lean")
    )
    return sorted(modules) or ["LeanFrontier"]


def declared_public_facts(candidate: Path, paths: Iterable[str]) -> dict[str, dict[str, bool]]:
    """Best-effort source ownership map for audit facts, limited to changed files.

    The receiver has already rejected generated syntax and submission changes are
    bounded.  Keeping this small parser here means an imported older module can
    never be counted as part of a new submission's award interface.
    """
    facts: dict[str, dict[str, bool]] = {}
    for relative in paths:
        if not relative.startswith("LeanFrontier/") or not relative.endswith(".lean"):
            continue
        namespace: list[str] = []
        for line in (candidate / relative).read_text(encoding="utf-8").splitlines():
            if match := NAMESPACE_RE.match(line):
                namespace.append(match.group(1))
                continue
            if END_RE.match(line):
                if namespace:
                    namespace.pop()
                continue
            if match := PUBLIC_DECLARATION_RE.match(line):
                prefix = ".".join(namespace)
                name = f"{prefix}.{match.group(1)}" if prefix else match.group(1)
                facts[name] = {
                    "generated": name.rsplit(".", 1)[-1].startswith("_"),
                    "alias": bool(DIRECT_ALIAS_RE.match(line)),
                    "restatement": False,
                }
    return facts


def run(command: list[str], cwd: Path, timeout: int, stdout: Path | None = None) -> subprocess.CompletedProcess[str]:
    """Run `command`, killing its whole process group if it times out. Its
    output goes to the file `stdout`, when one is named.

    `subprocess.run` kills only its direct child. Every Lean step here is
    `lake ...`, which starts `lean` underneath, so a timed-out probe left its
    `lean` running under PID 1; orphans piled up across probes until memory
    ran out. Each command now gets its own session, and the group dies with it.
    """
    with (
        stdout.open("wb") if stdout else contextlib.nullcontext(subprocess.PIPE) as sink,
        subprocess.Popen(command, cwd=cwd, text=True, stdout=sink, stderr=subprocess.PIPE, start_new_session=True) as process,
    ):
        try:
            output, errors = process.communicate(timeout=timeout)
        except subprocess.TimeoutExpired:
            try:
                os.killpg(process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            process.communicate()
            raise
    return subprocess.CompletedProcess(command, process.returncode, output, errors)


def statement_too_large(entrypoint: str, size: object, limit: int) -> str:
    """Say which term is measured. "Exceeds the normalized-term limit" read as
    the proof term: one producer shrank a proof five times against a limit
    that only ever measured the statement (#417)."""
    measured = f"is {size} bytes" if isinstance(size, int) else "could not be measured"
    return (
        f"{entrypoint}: the statement, elaborated and normalized, {measured}; the limit is {limit}. "
        "Only the statement is measured, not the proof: shorten the statement, for example by "
        "naming a large subexpression with a definition."
    )


def silent_failure(tool: str, module: str, returncode: int) -> str:
    """Name a failure that printed nothing, which is usually a kill.

    The v4.34.1 upgrade audit reported only "leanchecker rejected
    LeanFrontier.NumberTheory.MarkovTree". Locally the kernel accepts that
    module, peaking at 8 GB, and the audit's container then allowed 6 GB. The
    receiver's own recheck had the same blind message.
    """
    signal = -returncode if returncode < 0 else returncode - 128 if returncode > 128 else None
    if signal == 9:
        return f"{tool} was killed (signal 9) on {module}, most likely for exceeding the container's memory"
    if signal is not None:
        return f"{tool} was killed by signal {signal} on {module}"
    return f"{tool} exited {returncode} on {module} without output"


def failure_output(result: subprocess.CompletedProcess[str], limit: int = 2000) -> str:
    """Return the tail of a failed Lean command's output, stdout first.

    Lake prints elaboration errors on stdout and only `error: build failed` on
    stderr, so reporting stderr alone hid every actual Lean error. `trace:`
    lines echo the compiler invocation, and only use up the budget.
    """
    lines = [
        line
        for stream in (result.stdout, result.stderr)
        for line in (stream or "").strip().splitlines()
        if not line.startswith("trace:")
    ]
    return "\n".join(lines)[-limit:]


DIAGNOSTIC_LIMIT = 4000
# Lake prefixes the severity (`error: F.lean:7:64: ...`); plain `lean` suffixes
# it (`F.lean:7:64: error: ...`). A message runs until the next line that
# starts another message or is one of Lake's own status lines.
DIAGNOSTIC_RE = re.compile(
    r"^(?:(?P<severity>error|warning|info): (?P<file>\S+?\.lean):\d+:\d+: "
    r"|(?P<file_after>\S+?\.lean):\d+:\d+: (?P<severity_after>error|warning|info): )"
)
LAKE_STATUS_RE = re.compile(r"^(?:[✔✖⚠] \[|trace: |Some required targets logged failures:|(?:error|warning|info): )")


def lean_messages(output: str) -> list[tuple[str, str, str]]:
    """Split Lean/Lake output into (severity, file, text) messages."""
    messages: list[tuple[str, str, list[str]]] = []
    current: list[str] | None = None
    for line in output.splitlines():
        match = DIAGNOSTIC_RE.match(line)
        if match:
            severity = match.group("severity") or match.group("severity_after")
            file = (match.group("file") or match.group("file_after")).removeprefix("./")
            if "/LeanFrontier/" in file:
                file = "LeanFrontier/" + file.split("/LeanFrontier/", 1)[1]
            current = [line]
            messages.append((severity, file, current))
        elif current is not None and not LAKE_STATUS_RE.match(line):
            current.append(line)
        else:
            current = None
    return [(severity, file, "\n".join(lines).rstrip()) for severity, file, lines in messages]


def lean_errors(result: subprocess.CompletedProcess[str], files: set[str] | None, limit: int = DIAGNOSTIC_LIMIT) -> str:
    """The Lean diagnostics a submitter needs from a failed command.

    Every message about the submitter's own files, in the order Lean emitted
    them; otherwise every error, since an edit can break a module the
    submission did not touch. Warnings about untouched modules are dropped:
    after a Mathlib upgrade they can outnumber the one error that matters.
    Lake's failure summary and stderr follow. The first message is the
    likeliest cause, so an oversized report is cut from the end.
    """
    messages = lean_messages(result.stdout or "")
    chosen = [text for _, file, text in messages if files is not None and file in files]
    if not chosen:
        chosen = [text for severity, _, text in messages if severity == "error"]
    if not chosen:
        return failure_output(result, limit)
    stdout = (result.stdout or "").splitlines()
    summary: list[str] = []
    if "Some required targets logged failures:" in stdout:
        start = stdout.index("Some required targets logged failures:")
        summary = [stdout[start], *(line for line in stdout[start + 1:] if line.startswith("- "))]
    text = "\n".join([*chosen, *summary, *(result.stderr or "").strip().splitlines()])
    if len(text) <= limit:
        return text
    note = f"\n[{len(text) - limit} more characters elided]"
    return text[: limit - len(note)] + note


def deprecations(result: subprocess.CompletedProcess[str], files: set[str]) -> list[str]:
    """Deprecation warnings Lean reported about `files`.

    A deprecation is a warning under the pinned Mathlib and an error after a
    later one, so each admitted use is a future break in the upgrade audit.
    Other modules' deprecations are left alone: under the add-only rule the
    submitter cannot edit them.
    """
    return [
        text for severity, file, text in lean_messages(result.stdout or "")
        if severity == "warning" and file in files and "has been deprecated" in text.splitlines()[0]
    ]


def parse_audit(output: str) -> dict[str, Any]:
    findings: dict[str, Any] = {}
    for line in output.splitlines():
        try:
            item = json.loads(line)
        except json.JSONDecodeError:
            continue
        if isinstance(item, dict) and isinstance(item.get("name"), str):
            findings[item["name"]] = item
    return findings


def canonical_digest(item: dict[str, Any]) -> str | None:
    canonical = item.get("type_canonical")
    if not isinstance(canonical, str):
        return None
    return hashlib.sha256(canonical.encode("utf-8")).hexdigest()


def public_finding(item: dict[str, Any] | None) -> dict[str, Any] | None:
    if item is None:
        return None
    dependencies = item.get("type_dependencies", [])
    return {
        "name": item.get("name"),
        "kind": item.get("kind"),
        "axioms": item.get("axioms", []),
        "statement_sha256": canonical_digest(item),
        "type_dependencies": sorted(item for item in dependencies if isinstance(item, str)),
    }


def mathlib_duplicates(hints: set[str], mathlib_release: dict[str, str], report: Report) -> set[str] | None:
    """Look up exact Mathlib theorem fingerprints in the trusted pinned index.

    The index is generated by ``tools/build_mathlib_index.py`` from the same
    Lean-native canonical forms as candidate findings. Keeping this expensive
    whole-Mathlib traversal out of the PR path makes the v1 validation timeout
    enforceable without treating an inconclusive comparison as acceptance.
    """
    try:
        index = load_json(ROOT / "policy" / mathlib_release["fingerprint_index"])
        if index.get("format_version") != 1 or index.get("mathlib_revision") != mathlib_release["mathlib_revision"]:
            raise ValueError("Mathlib fingerprint index does not match the pinned revision")
        entries = index.get("fingerprints_by_type_hint")
        if not isinstance(entries, dict):
            raise ValueError("Mathlib fingerprint index has invalid entries")
        matches: set[str] = set()
        for hint in hints:
            values = entries.get(hint, [])
            if not isinstance(values, list) or any(not isinstance(value, str) for value in values):
                raise ValueError(f"Mathlib fingerprint index has invalid entry for hint {hint}")
            matches.update(values)
        report.observations["mathlib_exact_matches"] = len(matches)
        return matches
    except (OSError, KeyError, TypeError, ValueError, json.JSONDecodeError) as error:
        report.reject("BUILD_FAILED", f"Mathlib duplicate comparison failed: {error}")
        return None


def entrypoint_bodies(candidate: Path, modules: list[str], entrypoints: list[str]) -> dict[str, str]:
    """Statement text per entrypoint, matched by full name: the namespace open
    at the declaration plus the name as written, so `OrientedNode.pairwiseCoprime`
    inside `namespace LeanFrontier.MarkovTree` is the entrypoint
    `LeanFrontier.MarkovTree.OrientedNode.pairwiseCoprime`, and a theorem of the
    same short name in another module's namespace is not."""
    wanted = set(entrypoints)
    found: dict[str, str] = {}
    for module in modules:
        path = candidate / (module.replace(".", "/") + ".lean")
        if path.exists():
            for name, (body, _) in statement_goals(path).items():
                if name in wanted:
                    found[name] = body
    return found


def producer_signature(claim: dict[str, Any]) -> str:
    """Stable identity for quota accounting.

    The agent names the harness that produced the submission, which is the unit
    a quota should bind; the model is the fallback when no agent is recorded.
    """
    producer = claim.get("producer") or {}
    for key in ("agent", "model"):
        value = producer.get(key)
        if isinstance(value, str) and value.strip():
            return f"{key}:{value.strip()}"
    return "unrecorded"


def corpus_conjecture_state(base: Path | None) -> tuple[dict[str, int], dict[str, int]]:
    """Per producer: accepted theorems, and conjectures still unresolved.

    Resolution is read from the source rather than from an audit of the base
    tree: the contract requires a proving submission to add
    `theorem name : ConjectureName := ...`, so the shape is textual by
    construction.
    """
    theorems: dict[str, int] = {}
    unresolved: dict[str, int] = {}
    if base is None:
        return theorems, unresolved

    resolved: set[str] = set()
    for path in sorted((base / "LeanFrontier").rglob("*.lean")):
        try:
            code = strip_comments(path.read_text(encoding="utf-8"))
        except UnicodeDecodeError:
            continue
        for match in RESOLUTION_RE.finditer(code):
            resolved.add(match.group(1).rsplit(".", 1)[-1])

    conjecture_names: set[str] = set()
    for path in sorted((base / "LeanFrontier").rglob("*.lean")):
        conjecture_names |= declared_conjectures(path)

    for path in sorted((base / "Submissions").glob("*.json")):
        try:
            claim = load_json(path)
        except (OSError, ValueError):
            continue
        who = producer_signature(claim)
        for entrypoint in claim.get("entrypoints", []) or []:
            if not isinstance(entrypoint, str):
                continue
            short = entrypoint.rsplit(".", 1)[-1]
            if short in conjecture_names:
                if short not in resolved:
                    unresolved[who] = unresolved.get(who, 0) + 1
            else:
                theorems[who] = theorems.get(who, 0) + 1
    return theorems, unresolved


def submitted_conjectures(candidate: Path, modules: list[str]) -> dict[str, str]:
    """Every conjecture the submission adds, keyed by name, with its body.

    Deliberately not limited to declared entrypoints. A conjecture that is not
    an entrypoint still lands in the corpus and is still importable, so binding
    the quota and the probes to the claim would make both opt-in: a producer
    could add any number of unprobed conjectures simply by not naming them.
    """
    found: dict[str, str] = {}
    for module in modules:
        path = candidate / (module.replace(".", "/") + ".lean")
        if not path.exists():
            continue
        conjectures = declared_conjectures(path)
        for name, body in declared_statements(path):
            if name in conjectures:
                found[name] = body
    return found


def conjecture_quota(base: Path | None, candidate: Path, modules: list[str], entrypoints: list[str], claim: dict[str, Any], policy: dict[str, Any], report: Report) -> None:
    proposed = len(submitted_conjectures(candidate, modules))
    if not proposed:
        return
    theorems, unresolved = corpus_conjecture_state(base)
    who = producer_signature(claim)
    allowance = theorems.get(who, 0) * policy["unresolved_per_accepted_theorem"]
    held = unresolved.get(who, 0)
    report.observations["conjecture_quota"] = {
        "producer": who, "accepted_theorems": theorems.get(who, 0),
        "unresolved": held, "allowance": allowance, "proposed": proposed,
    }
    if held + proposed > allowance:
        report.reject(
            "CONJECTURE_QUOTA_EXCEEDED",
            f"{who} holds {held} unresolved conjectures and proposes {proposed}, "
            f"against an allowance of {allowance} from {theorems.get(who, 0)} accepted theorems")


def probe_goal(candidate: Path, probe_file: Path, goal: str, triviality: dict[str, Any], runs: list[dict[str, Any]] | None = None, context: tuple[str, str] = DEFAULT_PROBE_CONTEXT) -> str | None:
    """First bounded tactic that closes `goal` from the baseline, if any.

    Each attempt is appended to `runs` with its outcome and wall time, so a
    long receiver run shows whether the probes or the host were slow.
    """
    for tactic in triviality["baseline_probes"]:
        probe_file.write_text(probe_source(goal, tactic, context), encoding="utf-8")
        started = time.monotonic()
        try:
            result = run(["lake", "env", "lean", str(probe_file)], candidate, triviality["probe_timeout_seconds"])
            outcome = "closed" if result.returncode == 0 else "failed"
        except subprocess.TimeoutExpired:
            outcome = "timeout"
        except OSError:
            outcome = "error"
        if runs is not None:
            runs.append({"tactic": tactic, "outcome": outcome, "seconds": round(time.monotonic() - started, 3)})
        if outcome == "closed":
            return tactic
    return None


SMALL_CASES = ROOT / "tools" / "SmallCases.lean"
SMALL_CASE_MARK = "LEAN_JANITOR "


def small_case(candidate: Path, probe_file: Path, goal: str, triviality: dict[str, Any], runs: list[dict[str, Any]] | None = None, context: tuple[str, str] = DEFAULT_PROBE_CONTEXT) -> str | None:
    """A small case in which the conjecture `goal` (`: P`) is false, if one is found.

    The tactics of `probe_goal` seldom refute a statement that is false only at
    `n = 0` or on the empty type, because none of them picks a value. This
    search tries a few and proves each hypothesis. What it reports is only a
    suggestion: the case counts once Lean accepts it as a proof of the negation,
    in a file without the search. Skipped if the policy sets no time for it.
    """
    seconds = triviality.get("small_case_seconds")
    if not seconds:
        return None
    header, footer = context
    lines = header.splitlines(keepends=True)
    imports = "".join(line for line in lines if line.startswith("import "))
    rest = "".join(line for line in lines if not line.startswith("import "))
    search = SMALL_CASES.read_text(encoding="utf-8")
    probe_file.write_text(
        f"import Lean\nimport Mathlib\n{imports}{search}\n{rest}"
        f"theorem smallCaseCandidate {goal.strip()} := by\n  sorry\n{footer}"
        f"#lean_janitor 20000 150 {seconds * 1000}\n", encoding="utf-8")
    started = time.monotonic()
    found: dict[str, Any] | None = None
    try:
        # Loading Mathlib and the search itself come on top of the search time.
        result = run(["lake", "env", "lean", str(probe_file)], candidate, seconds + 60)
        outcome = "searched" if result.returncode == 0 else "failed"
        for line in result.stdout.splitlines():
            _, mark, text = line.partition(SMALL_CASE_MARK)
            if mark:
                try:
                    found = json.loads(text)["refuted"] or found
                except (ValueError, KeyError, TypeError):
                    outcome = "failed"
    except subprocess.TimeoutExpired:
        outcome = "timeout"
    except OSError:
        outcome = "error"
    if runs is not None:
        runs.append({"tactic": "small cases", "outcome": outcome, "seconds": round(time.monotonic() - started, 3)})
    if not found:
        return None
    term = f"exact fun h => absurd (@h {' '.join(found['args'])}) (by {found['tactic']})"
    return probe_goal(candidate, probe_file, negation(goal), {**triviality, "baseline_probes": [term]}, runs, context)


def negation(goal: str) -> str:
    """`goal` is `: P`, so its negation is `: ¬(P)`."""
    return f": ¬({goal.lstrip()[1:].strip()})"


LEAN_ERROR_RE = re.compile(r"^\S+?:\d+:\d+: error(?:\([^)]*\))?: (?P<message>.*)$", re.M)


def statement_error(candidate: Path, probe_file: Path, goal: str, triviality: dict[str, Any], runs: list[dict[str, Any]] | None = None, context: tuple[str, str] = DEFAULT_PROBE_CONTEXT) -> str | None:
    """Lean's first error if `goal` cannot be stated from the baseline, else None.

    The probes import Mathlib and the corpus as it was before this submission,
    so a statement naming a definition the submission introduces does not
    elaborate, and neither does a statement the receiver misread (#482). Every
    tactic then "failed" before running, which the report could not tell apart
    from a real attempt (Field Note 24). Stating the goal once, with no tactic,
    tells them apart and skips the tactics that cannot run.
    """
    probe_file.write_text(probe_source(goal, "sorry", context), encoding="utf-8")
    started = time.monotonic()
    error: str | None = None
    try:
        result = run(["lake", "env", "lean", str(probe_file)], candidate, triviality["probe_timeout_seconds"])
        outcome = "stated" if result.returncode == 0 else "not elaborated"
        if result.returncode != 0:
            found = LEAN_ERROR_RE.search(f"{result.stdout}\n{result.stderr}")
            error = found.group("message").strip()[:300] if found else "lean exited without an error message"
    except subprocess.TimeoutExpired:
        # Unknown, not unstatable: let the tactics try as before.
        outcome = "timeout"
    except OSError:
        outcome = "error"
    if runs is not None:
        attempt: dict[str, Any] = {"tactic": "statement", "outcome": outcome, "seconds": round(time.monotonic() - started, 3)}
        if error:
            attempt["error"] = error
        runs.append(attempt)
    return error


def baseline_probes(candidate: Path, modules: list[str], submitted: list[str], entrypoints: list[str], triviality: dict[str, Any], report: Report) -> None:
    """Try bounded tactics without importing a changed candidate module.

    A statement that cannot be stated from the baseline, typically because it
    names a definition the submission introduces, is recorded as
    "not elaborated" with Lean's reason, never a rejection: it was not tried.
    "inconclusive" means every tactic ran and none closed the goal.

    A theorem is probed in one direction: proving it from the baseline alone
    means it was already known. A conjecture is probed in both. Proving it
    means it is not a conjecture but a theorem the producer did not attempt,
    and refuting it means the corpus would be carrying a target that cannot be
    hit. Both directions reuse the same bounded tactic list, and refuting also
    tries small cases (`small_case`).
    """
    probe_file = SCRATCH / "baseline_probe.lean"
    probe_file.parent.mkdir(parents=True, exist_ok=True)
    kinds = entrypoint_kinds(candidate, modules, entrypoints)
    goals = dict(entrypoint_bodies(candidate, modules, entrypoints))
    # Undeclared conjectures are probed on the same terms as declared ones,
    # but only in the modules this submission touched: the corpus's existing
    # conjectures were probed when they landed and are not re-probed here.
    for name, body in submitted_conjectures(candidate, submitted).items():
        goals.setdefault(name, body)
        kinds.setdefault(name, "conjecture")
    # Each goal is stated with its module's imports, minus any module this
    # submission adds or changes: the probes see the baseline only.
    # `modules` is the whole tree (the audit needs it); only `submitted` is new.
    changed = {f"import {module}" for module in submitted}
    contexts: dict[str, tuple[str, str]] = {}
    for module in submitted:
        for name, (_, (header, footer)) in statement_goals(candidate / (module.replace(".", "/") + ".lean")).items():
            header = "".join(line + "\n" for line in header.splitlines() if line not in changed)
            for goal_name in goals:
                # Entrypoints are full names; undeclared conjectures are short ones.
                if goal_name == name or ("." not in goal_name and name.endswith("." + goal_name)):
                    contexts[goal_name] = (header, footer)
    outcomes: dict[str, str] = {}
    runs: dict[str, list[dict[str, Any]]] = {}
    for entrypoint, body in goals.items():
        conjecture = kinds.get(entrypoint) == "conjecture"
        attempts = runs.setdefault(entrypoint, [])
        context = contexts.get(entrypoint, DEFAULT_PROBE_CONTEXT)
        if statement_error(candidate, probe_file, body, triviality, attempts, context):
            outcomes[entrypoint] = "not elaborated"
            continue
        proved = probe_goal(candidate, probe_file, body, triviality, attempts, context)
        if proved:
            outcomes[entrypoint] = proved
            if conjecture:
                report.reject("CONJECTURE_PROVABLE", f"baseline-only probe '{proved}' proved conjecture {entrypoint}; it is a theorem, not a conjecture")
            else:
                report.reject("TRIVIAL_BASELINE_RESULT", f"baseline-only probe '{proved}' proved {entrypoint}")
            continue
        if conjecture:
            refuted = (probe_goal(candidate, probe_file, negation(body), triviality, attempts, context)
                       or small_case(candidate, probe_file, body, triviality, attempts, context))
            if refuted:
                outcomes[entrypoint] = f"refuted by {refuted}"
                report.reject("CONJECTURE_REFUTED", f"baseline-only probe '{refuted}' proved the negation of {entrypoint}")
                continue
        outcomes.setdefault(entrypoint, "inconclusive")
    report.observations["baseline_triviality_probes"] = outcomes
    every = [attempt for attempts in runs.values() for attempt in attempts]
    report.observations["baseline_probe_runs"] = {
        "attempts": len(every),
        "timeouts": sum(attempt["outcome"] == "timeout" for attempt in every),
        "seconds": round(sum(attempt["seconds"] for attempt in every), 3),
        "by_entrypoint": runs,
    }


def downstream_smoke(candidate: Path, modules: list[str], entrypoints: list[str], report: Report) -> None:
    """Check that a clean consumer module can import and name the public API."""
    client = SCRATCH / "downstream" / "Client.lean"
    client.parent.mkdir(parents=True, exist_ok=True)
    imports = "\n".join(f"import {module}" for module in sorted(set(modules)))
    checks = "\n".join(f"#check {entrypoint}" for entrypoint in entrypoints)
    client.write_text(f"{imports}\n\n{checks}\n", encoding="utf-8")
    try:
        result = run(["lake", "env", "lean", str(client)], candidate, 30)
    except (OSError, subprocess.TimeoutExpired) as error:
        report.reject("BUILD_FAILED", f"downstream import smoke test did not complete: {error}")
        return
    if result.returncode:
        report.reject("BUILD_FAILED", lean_errors(result, None) or "downstream import smoke test failed")
        return
    report.observations["downstream_import_smoke"] = "pass"


def kernel_recheck_command(module: str, tree: Iterable[str]) -> list[str]:
    """`leanchecker` for exactly `module`.

    `leanchecker <Module>` checks every built module under that name prefix
    (#429), and on Lean 4.36 for Linux it segfaults whenever there is more than
    one: the v4.36.0 upgrade audit (run 45151902129) died on the first corpus
    module that is also a folder, while each module checked alone passed, and
    v4.37.0-rc1 passes both. `--fresh` checks exactly one module, replaying its
    imports too, so it is slower (about 140 s on a runner) and is used only for
    a module with submodules.
    """
    if any(other.startswith(module + ".") for other in tree):
        return ["lake", "env", "leanchecker", "--fresh", module]
    return ["lake", "env", "leanchecker", module]


def replays_from_export(root: Path) -> bool:
    """Whether the pinned Lean checks an export instead of a compiled module.

    Lean 4.38 removed `leanchecker <Module>` and `--fresh` (lean4#16690). The
    other way exists before that too, but there it rejects some valid proofs,
    such as one that uses `Quot.lift` and never names `Quot` (lean4#17160), so
    earlier versions keep the old one.
    """
    version = re.search(r":v(\d+)\.(\d+)\.", (root / "lean-toolchain").read_text(encoding="utf-8"))
    return version is None or (int(version[1]), int(version[2])) >= (4, 38)


EXPORTED_KINDS = ("axiom", "def", "opaque", "quot", "thm")


def exported_constants(export: Path) -> dict[tuple[str | int, ...], str]:
    """{declaration: kind} for everything `leanexport` wrote to `export`.

    One JSON object a line. Names form a prefix table that declarations refer
    to by number. Nearly every line is an expression, and is skipped unparsed.
    """
    names: dict[int, tuple[str | int, ...]] = {0: ()}
    found: dict[tuple[str | int, ...], str] = {}
    declarations = tuple(f'{{"{kind}":' for kind in (*EXPORTED_KINDS, "inductive"))
    with export.open(encoding="utf-8") as lines:
        for line in lines:
            if line.startswith('{"in":'):
                item = json.loads(line)
                part = item["str"] if "str" in item else item["num"]
                names[item["in"]] = (*names[part["pre"]], part["str"] if "str" in item else part["i"])
            elif line.startswith(declarations):
                for kind, value in json.loads(line).items():
                    if kind == "inductive":
                        for group, member in (("types", "inductive"), ("ctors", "ctor"), ("recs", "rec")):
                            found.update((names[entry["name"]], member) for entry in value[group])
                    else:
                        found[names[value["name"]]] = kind
    return found


def replay_from_export(root: Path, modules: list[str], timeout: int, allowed_axioms: set[str]) -> tuple[str, str] | None:
    """Check `modules`, and all they depend on, in an empty environment.

    `leanexport` writes the modules' declarations and their dependencies,
    Mathlib's included, to a file, and `leanchecker` gives each to the kernel.
    Returns the diagnostic code and message of a failure, or None.

    The checker vouches only for what is in the file: it accepts an empty one,
    and one where a theorem has become an axiom. So the file is first compared
    with what the compiled modules hold, by name and kind, and may assume no
    axiom outside the policy.
    """
    label = ", ".join(modules) if len(modules) < 4 else f"{len(modules)} modules"

    def failed(tool: str, result: subprocess.CompletedProcess[str]) -> tuple[str, str]:
        return "KERNEL_RECHECK_FAILED", failure_output(result) or silent_failure(tool, label, result.returncode)

    listing = run(["lake", "exe", "frontier-audit", "--", "--constants", *modules], root, timeout)
    if listing.returncode:
        return failed("frontier-audit", listing)
    rows = [json.loads(line) for line in listing.stdout.splitlines() if line.startswith("{")]
    constants = {tuple(row["name"]): row for row in rows if "name" in row}
    if not constants:
        return "KERNEL_RECHECK_FAILED", f"found no declaration to check in {label}"
    # Beside the build, not in /tmp: that is memory in the receiver's container.
    (root / ".lake").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="leanfrontier-replay-", dir=root / ".lake") as directory:
        export = Path(directory) / "constants.export"
        arguments = [row["argument"] for row in constants.values()]
        # As Lake runs it: a name it cannot find is then a failure, not a skip.
        command = ["env", "LEAN_ABORT_ON_PANIC=1", "lake", "env", "leanexport", *modules, "--", *arguments]
        exporting = run(command, root, timeout, stdout=export)
        if exporting.returncode:
            return failed("leanexport", exporting)
        exported = exported_constants(export)
        missing = sorted(row["argument"] for name, row in constants.items() if exported.get(name) != row["kind"])
        if missing:
            more = f" and {len(missing) - 5} more" if len(missing) > 5 else ""
            return "KERNEL_RECHECK_FAILED", f"leanexport left out {', '.join(missing[:5])}{more}, so the kernel could not check {label}"
        assumed = {".".join(map(str, name)) for name, kind in exported.items() if kind == "axiom"} - allowed_axioms
        if assumed:
            return "UNAUTHORIZED_AXIOM", f"{label} depends on prohibited axioms: {sorted(assumed)}"
        checking = run(["lake", "env", "leanchecker", "--from-export", str(export)], root, timeout)
        if checking.returncode:
            return failed("leanchecker", checking)
    # An import keeps one copy of a theorem that two modules hold, the last
    # one's, so a module imported alone is checked on its own copies.
    shadowed = [row["shadowed"] for row in rows if "shadowed" in row]
    if shadowed and len(modules) == 1:
        return "KERNEL_RECHECK_FAILED", f"{label} holds a theorem that its imports replace with another proof"
    for module in shadowed:
        if problem := replay_from_export(root, [module], timeout, allowed_axioms):
            return problem
    return None


def kernel_recheck(candidate: Path, modules: list[str], limits: dict[str, Any], report: Report,
                   tree: Iterable[str] = (), allowed_axioms: Iterable[str] = ()) -> None:
    """Replay the submitted modules through the kernel with `leanchecker`.

    `lake build` and the axiom audit both trust the elaborated environment that
    the build produced. `leanchecker` re-checks those declarations against the
    kernel from their compiled form, so a proof accepted through an elaborator
    bug does not reach the corpus on the elaborator's word alone. Imported
    modules are trusted here: each was rechecked when it was admitted. From
    Lean 4.38 they are checked again, see `replay_from_export`.
    """
    if replays_from_export(candidate):
        try:
            problem = replay_from_export(candidate, modules, limits["kernel_recheck_fresh_timeout_seconds"], set(allowed_axioms))
        except (OSError, ValueError, KeyError, subprocess.TimeoutExpired) as error:
            problem = "KERNEL_RECHECK_FAILED", f"the kernel replay did not complete: {str(error)[:500]}"
        if problem:
            report.reject(*problem)
        else:
            report.observations["kernel_recheck"] = "pass"
        return
    tree = set(tree) | set(modules)
    for module in modules:
        command = kernel_recheck_command(module, tree)
        timeout = limits["kernel_recheck_fresh_timeout_seconds" if "--fresh" in command else "kernel_recheck_timeout_seconds"]
        try:
            result = run(command, candidate, timeout)
        except (OSError, subprocess.TimeoutExpired) as error:
            report.reject("KERNEL_RECHECK_FAILED", f"leanchecker did not complete for {module}: {error}")
            return
        if result.returncode:
            report.reject("KERNEL_RECHECK_FAILED", failure_output(result) or silent_failure("leanchecker", module, result.returncode))
            return
    report.observations["kernel_recheck"] = "pass"


def lean_audit(base: Path | None, candidate: Path, modules: list[str], submitted: list[str], declared_facts: dict[str, dict[str, bool]], metadata: dict[str, Any], limits: dict[str, Any], axioms: dict[str, Any], mathlib_release: dict[str, str], accepted: set[str], report: Report) -> None:
    try:
        build = run(["lake", "build"], candidate, limits["build_timeout_seconds"])
    except (OSError, subprocess.TimeoutExpired) as error:
        report.reject("BUILD_FAILED", f"Lake build did not complete: {error}")
        return
    own = {module.replace(".", "/") + ".lean" for module in submitted}
    if build.returncode:
        report.reject("BUILD_FAILED", lean_errors(build, own) or "Lake build failed")
        return
    deprecated = deprecations(build, own)
    if deprecated:
        text = "\n".join(deprecated)
        if len(text) > DIAGNOSTIC_LIMIT:
            note = f"\n[{len(text) - DIAGNOSTIC_LIMIT} more characters elided]"
            text = text[: DIAGNOSTIC_LIMIT - len(note)] + note
        report.reject("DEPRECATED_API", text)
        return
    kernel_recheck(candidate, submitted, limits, report, modules, axioms.get("allowed_axioms", []))
    if not report.accepted:
        return
    try:
        audit = run(["lake", "exe", "frontier-audit", "--", *modules], candidate, limits["validation_timeout_seconds"] - limits["build_timeout_seconds"])
    except (OSError, subprocess.TimeoutExpired) as error:
        report.reject("BUILD_FAILED", f"Lean audit did not complete: {error}")
        return
    if audit.returncode:
        report.reject("BUILD_FAILED", lean_errors(audit, None) or "Lean audit failed")
        return
    findings = parse_audit(audit.stdout)
    # The umbrella is imported, so every accepted declaration should be visible
    # here. Any that is not, this submission removed, renamed, or overwrote.
    regressions = corpus_regressions(accepted, findings)
    if regressions:
        report.reject("CORPUS_REGRESSION", regression_message(regressions))
    report.observations["corpus_entrypoints_checked"] = len(accepted)
    entrypoints = metadata.get("entrypoints", [])
    # Findings now span the accepted corpus as well, so the Mathlib comparison
    # is kept to declarations this submission actually introduces.
    # A separate name: `submitted` is the module list, and the baseline probes
    # below need it to find conjectures the claim does not list. Reusing it for
    # declarations left every undeclared conjecture unprobed.
    introduced = set(declared_facts) | set(entrypoints)
    candidate_hints = {
        item.get("type_hint")
        for name, item in findings.items()
        if name in introduced and isinstance(item.get("type_hint"), str)
    }
    baseline_fingerprints = mathlib_duplicates(candidate_hints, mathlib_release, report)
    for entrypoint in entrypoints:
        finding = findings.get(entrypoint)
        if finding is None:
            report.reject("BUILD_FAILED", f"declared entrypoint was not found by the Lean audit: {entrypoint}")
            continue
        if finding.get("kind") not in {"theorem", "conjecture"}:
            report.reject("SCHEMA_INVALID", f"entrypoint is neither a theorem nor a conjecture: {entrypoint}")
        term_bytes = finding.get("normalized_term_bytes")
        if not isinstance(term_bytes, int) or term_bytes > limits["max_normalized_term_bytes"]:
            report.reject("RESOURCE_LIMIT_EXCEEDED", statement_too_large(entrypoint, term_bytes, limits["max_normalized_term_bytes"]))
        used_axioms = set(finding.get("axioms", []))
        # `always_reject` is not merely the complement of `allowed_axioms`: an
        # axiom named there stays prohibited even if someone later permits it.
        prohibited = (used_axioms - set(axioms["allowed_axioms"])) | (
            used_axioms & set(axioms["always_reject"]))
        if prohibited:
            report.reject("UNAUTHORIZED_AXIOM", f"{entrypoint} depends on prohibited axioms: {sorted(prohibited)}")
        fingerprint = canonical_digest(finding)
        same_corpus = [name for name, item in findings.items() if name != entrypoint and canonical_digest(item) == fingerprint]
        if same_corpus:
            report.reject("DUPLICATE_STATEMENT", f"{entrypoint} duplicates LeanFrontier declaration {sorted(same_corpus)[0]}")
        if baseline_fingerprints is not None and fingerprint in baseline_fingerprints:
            report.reject("DUPLICATE_STATEMENT", f"{entrypoint} has an exact elaborated statement already in Mathlib")
    if report.accepted:
        baseline_probes(candidate, modules, submitted, entrypoints, load_json(DEFAULT_TRIVIALITY), report)
    if report.accepted:
        downstream_smoke(candidate, modules, entrypoints, report)
    report.observations["build"] = "pass"
    report.observations["entrypoints"] = {name: public_finding(findings.get(name)) for name in entrypoints}
    audited_declarations: dict[str, dict[str, Any] | None] = {}
    for name, facts in sorted(declared_facts.items()):
        finding = public_finding(findings.get(name))
        if finding is not None:
            finding.update(facts)
        audited_declarations[name] = finding
    report.observations["audited_declarations"] = audited_declarations


def export_git_ref(ref: str, destination: Path) -> None:
    process = subprocess.run(["git", "archive", ref], stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False)
    if process.returncode:
        raise RuntimeError(process.stderr.decode().strip())
    unpack = subprocess.run(["tar", "-x", "-C", str(destination)], input=process.stdout, check=False)
    if unpack.returncode:
        raise RuntimeError("unable to materialize base Git reference")


def commits_behind(base_ref: str, cwd: Path) -> int:
    """Commits on `base_ref` that the checked-out HEAD does not contain."""
    process = subprocess.run(["git", "rev-list", "--count", f"HEAD..{base_ref}"], cwd=cwd, capture_output=True, text=True, check=False)
    if process.returncode:
        raise RuntimeError(process.stderr.strip() or "git rev-list failed")
    return int(process.stdout.strip())


def parse_args(argv: list[str] | None) -> argparse.Namespace:
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group()
    source.add_argument("--base-dir", type=Path, help="trusted baseline tree")
    source.add_argument("--base-ref", help="Git ref used as the trusted baseline")
    parser.add_argument("--candidate-dir", type=Path, default=Path.cwd(), help="candidate tree (default: current directory)")
    parser.add_argument("--json-out", type=Path, help="write the structured receiver report here")
    parser.add_argument("--preflight-only", action="store_true", help="do not run Lake or Lean")
    parser.add_argument("--bootstrap", action="store_true", help="validate the initial seed without a baseline tree")
    parser.add_argument("--behind-by", type=int, help="commits on the base the candidate lacks, as computed by trusted CI")
    return parser.parse_args(argv)


def main(argv: list[str] | None = None) -> int:
    args = parse_args(argv)
    candidate = args.candidate_dir.resolve()
    report = Report()
    if not candidate.is_dir():
        report.reject("PATH_POLICY_VIOLATION", "candidate directory does not exist")
    limits = load_json(DEFAULT_LIMITS)
    axioms = load_json(DEFAULT_AXIOMS)
    triviality = load_json(DEFAULT_TRIVIALITY)
    try:
        mathlib_release = load_release_policy(DEFAULT_MATHLIB_RELEASE)
    except ReleasePolicyError as error:
        report.reject("BUILD_FAILED", str(error))
        mathlib_release = None
    base: Path | None = args.base_dir.resolve() if args.base_dir else None
    temporary: tempfile.TemporaryDirectory[str] | None = None
    try:
        if args.base_ref:
            temporary = tempfile.TemporaryDirectory(prefix="leanfrontier-base-")
            base = Path(temporary.name)
            try:
                export_git_ref(args.base_ref, base)
            except RuntimeError as error:
                report.reject("PATH_POLICY_VIOLATION", f"cannot export base ref {args.base_ref}: {error}")
        if base is None and not args.bootstrap:
            report.reject("PATH_POLICY_VIOLATION", "provide --base-dir or --base-ref (or use --bootstrap only for the initial seed)")
        behind = args.behind_by
        if behind is None and args.base_ref:
            try:
                behind = commits_behind(args.base_ref, candidate)
            except (OSError, RuntimeError, ValueError):
                behind = None
        if behind:
            # The receiver diffs trees, so everything the base gained since the
            # branch point would read as this submission deleting and editing
            # files. Say what is actually wrong instead.
            report.reject("BRANCH_BEHIND", f"the branch is {behind} commit{'s' if behind != 1 else ''} behind the base; update it from main and validate again")
        changed, metadata = ({}, None) if behind else static_preflight(base, candidate, limits, mathlib_release or {"mathlib_revision": ""}, triviality, report)
        if report.accepted and metadata is not None:
            # Textual, so it runs with the other cheap checks rather than after
            # a Mathlib build the submission was never going to survive.
            conjecture_quota(
                base, candidate, submitted_modules(changed),
                [e for e in metadata.get("entrypoints", []) if isinstance(e, str)],
                metadata, load_json(DEFAULT_CONJECTURE), report)
        if report.accepted and not args.preflight_only and not report.observations.get("docs_only"):
            if metadata is None:
                report.reject("SCHEMA_INVALID", "no valid metadata record was available for audit")
            else:
                lean_audit(base, candidate, modules_for(candidate, changed), submitted_modules(changed), declared_public_facts(candidate, changed), metadata, limits, axioms, mathlib_release or {}, accepted_entrypoints(base), report)
    finally:
        if temporary:
            temporary.cleanup()
    payload = report.json()
    print(json.dumps(payload, indent=2, sort_keys=True))
    if args.json_out:
        args.json_out.parent.mkdir(parents=True, exist_ok=True)
        args.json_out.write_text(json.dumps(payload, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    return 0 if report.accepted else 1
