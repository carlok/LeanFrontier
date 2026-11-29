"""Write a comparator challenge for one corpus module from the receiver's own reading.

Usage: make_challenge.py <root> <Module.Name> [--break]
Writes Challenge/<Last>.lean and comparator-<Last>.json under <root>, and
prints one JSON line describing the module. Declared theorem entrypoints are
restated with `sorry` in the context the receiver rebuilds (statement_goals);
the module's own `def`/`abbrev` declarations become definition holes
(`signature := sorry`), each in its own scope, in source order.
"""
import json, re, sys
from pathlib import Path

root = Path(sys.argv[1]).resolve(); module = sys.argv[2]
break_it = len(sys.argv) > 3 and sys.argv[3] == "--break"
sys.path.insert(0, str(root / "tools"))
import frontier_validate as fv
from screen_statements import declared_entrypoints

NAME = fv.DECLARATION_NAME
DEF_RE = re.compile(rf"^[ \t]*(?:@\[[^\]]*\][ \t]*)?(?P<mods>(?:(?:noncomputable|private|protected|partial|unsafe|public)[ \t]+)*)(?:def|abbrev)[ \t]+(?P<name>{NAME})", re.M)
TYPE_RE = re.compile(r"^[ \t]*(?:@\[[^\]]*\][ \t]*)?(?:(?:noncomputable|private|protected|public)[ \t]+)*(structure|inductive|class|instance)\b", re.M)

def scoped(code, offset, name, text):
    scopes = fv.open_scopes(code, offset)
    prefix = name.rpartition(".")[0]
    if prefix:
        scopes.append(("namespace", prefix, []))
    out = ["set_option autoImplicit false"]
    for keyword, scope, lines in scopes:
        if keyword:
            out.append(f"{keyword} {scope}".rstrip())
        out += lines
    out += text
    out += [f"end {scope}".rstrip() for keyword, scope, _ in reversed(scopes) if keyword]
    return out

path = root / (module.replace(".", "/") + ".lean")
claims = declared_entrypoints(root)
code = fv.strip_comments(path.read_text())
conjectures = {m.group(1) for m in fv.CONJECTURE_RE.finditer(code)}
own_types = sorted({m.group(1) for m in TYPE_RE.finditer(code)})
items = []  # (offset, kind, full name, lines)
for name, body, offset in fv.declarations(code):
    full = f"{fv.namespace_at(code, offset, '')}.{name}".lstrip(".")
    if full not in claims:
        continue
    stmt = body.strip()
    items.append((offset, "theorem", full, stmt, name))
holes = []
for m in DEF_RE.finditer(code):
    name = m.group("name")
    if name in conjectures or "private" in m.group("mods").split():
        continue
    end = fv.statement_end(code, m.end())
    if end is None:
        continue
    signature = code[m.end():end].rstrip()
    full = f"{fv.namespace_at(code, m.start(), '')}.{name}".lstrip(".")
    mods = " ".join(w for w in m.group("mods").split() if w in ("noncomputable", "private", "protected"))
    items.append((m.start(), "hole", full, signature, name, mods))
    holes.append(full)
items.sort(key=lambda item: item[0])
theorems = [item[2] for item in items if item[1] == "theorem"]
last = module.rsplit(".", 1)[-1] + ("Broken" if break_it else "")
lines = [*[f"import {m}" for m in fv.IMPORT_RE.findall(code)], ""]
for item in items:
    offset, kind, full = item[0], item[1], item[2]
    short = item[4].rsplit(".", 1)[-1]
    if kind == "theorem":
        stmt = item[3]
        if break_it and full == theorems[0]:
            stmt = stmt.replace("≤", "<", 1) if "≤" in stmt else stmt.replace("=", "≠", 1)
        lines += scoped(code, offset, item[4], [f"theorem {short} {stmt} := by", "  sorry"]) + [""]
    else:
        mods = (item[5] + " ") if item[5] else ""
        lines += scoped(code, offset, item[4], [f"{mods}def {short} {item[3]} := sorry"]) + [""]
(root / "Challenge").mkdir(exist_ok=True)
(root / "Challenge" / f"{last}.lean").write_text("\n".join(lines) + "\n")
(root / f"comparator-{last}.json").write_text(json.dumps({
    "challenge_module": f"Challenge.{last}", "solution_module": module,
    "theorem_names": theorems, "definition_names": holes,
    "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"]}, indent=1))
print(json.dumps({"module": module, "last": last, "theorems": len(theorems), "holes": len(holes),
                  "claimed_conjectures": len(conjectures & {c.rsplit('.', 1)[-1] for c in claims}),
                  "own_types": own_types}))
