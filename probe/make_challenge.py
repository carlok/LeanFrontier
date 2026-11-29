"""Write a comparator challenge for one corpus module from the receiver's own reading.

Usage: make_challenge.py <worktree> <Module.Name>
Writes Challenge/<Last>.lean and comparator-<Last>.json in the worktree.
Each declared entrypoint of the module is restated with `sorry`, in the
context the receiver rebuilds (statement_goals). Definitions of the module
that the statements mention are copied as definition holes (signature := sorry).
"""
import json, re, sys
from pathlib import Path

root = Path(sys.argv[1]).resolve(); module = sys.argv[2]
break_it = len(sys.argv) > 3 and sys.argv[3] == "--break"
sys.path.insert(0, str(root / "tools"))
import frontier_validate as fv
from screen_statements import declared_entrypoints, DEFINITION_RE

path = root / (module.replace(".", "/") + ".lean")
claims = declared_entrypoints(root)
goals = fv.statement_goals(path)
wanted = sorted(n for n in goals if n in claims)
code = fv.strip_comments(path.read_text())
imports = [m for m in fv.IMPORT_RE.findall(code)]
last = module.rsplit(".", 1)[-1] + ("Broken" if break_it else "")
lines = ["import Mathlib", *[f"import {m}" for m in imports if m != "Mathlib"], ""]
for name in wanted:
    body, (header, footer) = goals[name]
    context = [l for l in header.splitlines() if not l.startswith("import ") and not l.startswith("set_option autoImplicit")]
    short = name.rsplit(".", 1)[-1]
    # the declared name relative to the innermost namespace the header opens
    stmt = body.strip()
    if break_it and name == wanted[0]:
        stmt = stmt.replace("≤", "<", 1) if "≤" in stmt else stmt.replace("=", "≠", 1)
    lines += ["set_option autoImplicit false", *context, f"theorem {short} {stmt} := by", "  sorry", *footer.splitlines(), ""]
(root / "Challenge").mkdir(exist_ok=True)
(root / "Challenge" / f"{last}.lean").write_text("\n".join(lines) + "\n")
(root / f"comparator-{last}.json").write_text(json.dumps({
    "challenge_module": f"Challenge.{last}", "solution_module": module,
    "theorem_names": wanted, "definition_names": [],
    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]}, indent=1))
print(len(wanted), "theorems:", wanted)
