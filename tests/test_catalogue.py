from __future__ import annotations

import importlib.util
import json
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
SPEC = importlib.util.spec_from_file_location(
    "generate_catalogue", ROOT / "tools" / "generate_catalogue.py"
)
assert SPEC is not None and SPEC.loader is not None
catalogue = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = catalogue
SPEC.loader.exec_module(catalogue)


class CatalogueTests(unittest.TestCase):
    def test_only_declared_entrypoints_are_catalogued(self) -> None:
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root / "LeanFrontier").mkdir()
            (root / "Submissions").mkdir()
            (root / "LeanFrontier" / "Toy.lean").write_text(
                """namespace LeanFrontier.Toy

/-- The public theorem. -/
theorem listed : True := trivial

/-- An implementation helper, deliberately not an entrypoint. -/
theorem helper : True := trivial
""",
                encoding="utf-8",
            )
            (root / "Submissions" / "toy.json").write_text(
                json.dumps(
                    {
                        "submission_id": "toy",
                        "producer": {"agent": "test-agent"},
                        "origin_mode": "mathlib_extension",
                        "entrypoints": ["LeanFrontier.Toy.listed"],
                    }
                ),
                encoding="utf-8",
            )

            rendered = catalogue.render(root)

        self.assertIn("LeanFrontier.Toy.listed", rendered)
        self.assertNotIn("LeanFrontier.Toy.helper", rendered)
        self.assertIn("The public theorem.", rendered)

    def test_a_theorem_mathlib_gained_later_says_so(self) -> None:
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            for folder in ("LeanFrontier", "Submissions", "policy"):
                (root / folder).mkdir()
            (root / "LeanFrontier" / "Toy.lean").write_text(
                "namespace LeanFrontier.Toy\n\ntheorem a : True := trivial\n\ntheorem b : True := trivial\n\nend LeanFrontier.Toy\n",
                encoding="utf-8")
            (root / "Submissions" / "toy.json").write_text(json.dumps({
                "submission_id": "toy", "producer": {"agent": "test-agent"},
                "entrypoints": ["LeanFrontier.Toy.a", "LeanFrontier.Toy.b"]}), encoding="utf-8")
            (root / "policy" / "now-in-mathlib.json").write_text(json.dumps({"policy_version": "0.1", "theorems": [{
                "entrypoint": "LeanFrontier.Toy.a", "submission_id": "toy", "mathlib_name": "Toy.upstream",
                "first_release": "v4.37.0", "mathlib_pull_request": 43745}]}), encoding="utf-8")
            cards = catalogue.render(root).split("<article>")[1:]
        marked = [card for card in cards if "In Mathlib" in card]
        self.assertEqual(len(marked), 1)
        self.assertIn("LeanFrontier.Toy.a", marked[0])
        self.assertIn("since v4.37.0", marked[0])
        self.assertIn("Toy.upstream", marked[0])

    def test_every_declared_entrypoint_shape_is_catalogued(self) -> None:
        """Six entrypoints were missing on 4 October: proofs by pattern matching,
        dotted names, a second namespace in one module, and a conjecture."""
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root / "LeanFrontier").mkdir()
            (root / "Submissions").mkdir()
            (root / "LeanFrontier" / "Toy.lean").write_text(
                """namespace LeanFrontier.Toy

theorem by_cases : ∀ n : Nat, 0 < n + 1
  | 0 => by decide
  | n + 1 => by omega

theorem Pair.swap_swap (p : Nat × Nat) : p.swap.swap = p := rfl

/-- Stated, not proved. -/
def Open : Prop := ∀ n : Nat, n = n

end LeanFrontier.Toy

namespace LeanFrontier.Other

theorem elsewhere : True := trivial

end LeanFrontier.Other
""",
                encoding="utf-8",
            )
            entrypoints = [
                "LeanFrontier.Toy.by_cases",
                "LeanFrontier.Toy.Pair.swap_swap",
                "LeanFrontier.Toy.Open",
                "LeanFrontier.Other.elsewhere",
            ]
            (root / "Submissions" / "toy.json").write_text(
                json.dumps({"submission_id": "toy", "entrypoints": entrypoints}), encoding="utf-8"
            )
            found = {item["name"]: item for item in catalogue.entries(root, set(entrypoints))}
            rendered = catalogue.render(root, drawn=False)

        self.assertEqual(sorted(found), sorted(entrypoints))
        self.assertEqual(found["LeanFrontier.Toy.by_cases"]["statement"], ": ∀ n : Nat, 0 < n + 1")
        self.assertEqual(found["LeanFrontier.Toy.Open"]["kind"], "conjecture, open")
        self.assertIn("<dt>Kind</dt><dd>conjecture, open</dd>", rendered)

    def test_corpus_shape_reports_both_measures(self) -> None:
        """An import is one line and gameable; a statement mentioning a constant is not."""
        shape = catalogue.corpus_shape(ROOT)
        self.assertGreater(len(shape["modules"]), 0)
        self.assertIn(
            ("LeanFrontier.NumberTheory.FordCircle", "LeanFrontier.NumberTheory.Mediant"),
            shape["edges"],
        )
        self.assertIn("LeanFrontier.Mediant.crossDet", shape["shared"])
        self.assertGreaterEqual(len(shape["shared"][ "LeanFrontier.Mediant.crossDet"]), 2)

    def test_the_graph_input_is_a_function_of_the_corpus(self) -> None:
        """The catalogue is committed; a layout input that wandered would diff every run."""
        shape = catalogue.corpus_shape(ROOT)
        groups = catalogue.components(shape["modules"], shape["edges"])
        self.assertEqual(groups, catalogue.components(shape["modules"], shape["edges"]))
        self.assertEqual(sorted(m for g in groups for m in g), sorted(shape["modules"]))
        sources = [catalogue.dot_source(g, shape["edges"]) for g in groups if len(g) > 1]
        self.assertEqual(sum(s.count(" -> ") for s in sources), len(shape["edges"]))
        self.assertEqual(sum(s.count("[label=") for s in sources),
                         sum(len(g) for g in groups if len(g) > 1))

    def test_checking_compares_the_graph_not_its_drawing(self) -> None:
        """A different Graphviz on the checking machine must not fail a current catalogue."""
        shape = catalogue.corpus_shape(ROOT)
        undrawn = catalogue.graph_section(shape, drawn=False)
        self.assertNotIn("<svg", undrawn)
        redrawn = undrawn.replace('"></div>', '"><svg>any layout at all</svg></div>')
        self.assertEqual(catalogue.comparable(redrawn), catalogue.comparable(undrawn))
        # But the graph itself changing is a change.
        edges = [edge for edge in shape["edges"] if "Mediant" not in edge[1]]
        fewer = catalogue.graph_section({**shape, "edges": edges}, drawn=False)
        self.assertNotEqual(catalogue.comparable(fewer), catalogue.comparable(undrawn))

    def test_a_drawn_catalogue_checks_without_graphviz(self) -> None:
        """The generated-output gate checks the catalogue and has no Graphviz.

        Not the committed catalogue: on a submission branch it is stale by
        design until the post-merge writer regenerates it, and asserting
        otherwise failed every submission (#404).
        """
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            for part in ("LeanFrontier", "Submissions", "receiver-observations"):
                shutil.copytree(ROOT / part, root / part)
            # A page as a writer with some Graphviz version would leave it.
            page = catalogue.render(root, drawn=False).replace(
                '"></div>', '"><svg>drawn elsewhere</svg></div>'
            )
            (root / catalogue.DESTINATION).parent.mkdir(parents=True)
            (root / catalogue.DESTINATION).write_text(page, encoding="utf-8")
            result = subprocess.run(
                [sys.executable, str(ROOT / "tools" / "generate_catalogue.py"), "--root", str(root), "--check"],
                capture_output=True, text=True, env={"PATH": ""},
            )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    @unittest.skipIf(shutil.which("dot") is None, "Graphviz is not installed")
    def test_each_connected_group_is_drawn_once(self) -> None:
        shape = catalogue.corpus_shape(ROOT)
        drawn = catalogue.graph_section(shape)
        groups = [g for g in catalogue.components(shape["modules"], shape["edges"]) if len(g) > 1]
        self.assertEqual(drawn.count("<svg"), len(groups))
        self.assertNotIn(' id="', drawn)

    def test_prose_containing_theorem_does_not_swallow_the_next_declaration(self) -> None:
        """`finditer` does not overlap: a match inside prose hides the real one."""
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            (root / "LeanFrontier").mkdir()
            (root / "Submissions").mkdir()
            (root / "LeanFrontier" / "Toy.lean").write_text(
                """/-!
# A module whose prose mentions declarations

Nicomachus's theorem is the companion statement for cubes.
-/

namespace LeanFrontier.Toy

/-- The first public theorem. -/
theorem first : True := trivial

/-- The second public theorem. -/
theorem second : True := trivial
""",
                encoding="utf-8",
            )
            (root / "Submissions" / "toy.json").write_text(
                json.dumps(
                    {
                        "submission_id": "toy",
                        "producer": {"agent": "test-agent"},
                        "origin_mode": "mathlib_extension",
                        "entrypoints": ["LeanFrontier.Toy.first", "LeanFrontier.Toy.second"],
                    }
                ),
                encoding="utf-8",
            )

            rendered = catalogue.render(root)

        self.assertIn("LeanFrontier.Toy.first", rendered)
        self.assertIn("LeanFrontier.Toy.second", rendered)
        self.assertIn("The first public theorem.", rendered)


if __name__ == "__main__":
    unittest.main()
