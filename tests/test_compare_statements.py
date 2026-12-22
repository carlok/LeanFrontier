from __future__ import annotations

import contextlib
import io
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import compare_statements as compare  # noqa: E402

SOURCE = """import Mathlib.Order.Basic
import LeanFrontier.Other

namespace LeanFrontier.Toy

variable {R : Type*} [CommRing R]

/-- Twice. -/
noncomputable def twice (x : R) : R := x + x

private def hidden (n : Nat) : Nat := n

theorem helper : True := trivial

theorem twice_le (n : Nat) : n ≤ n + n := by
  omega

theorem Pair.swap (p : Nat × Nat) : p.swap.swap = p := rfl

end LeanFrontier.Toy
"""
CLAIMED = {"LeanFrontier.Toy.twice_le", "LeanFrontier.Toy.Pair.swap"}


def failure(step: str, text: str) -> dict[str, object]:
    return {"report": {"build_solution": {"judgement": "success"}, step: {"judgement": "failure", "output": {"str": {"string": text}}}}}


class ChallengeTests(unittest.TestCase):
    def setUp(self) -> None:
        self.made = compare.challenge(SOURCE, CLAIMED)

    def test_only_claimed_theorems_are_restated_and_none_is_proved(self) -> None:
        self.assertEqual(self.made["theorems"], ["LeanFrontier.Toy.twice_le", "LeanFrontier.Toy.Pair.swap"])
        self.assertIn("theorem twice_le (n : Nat) : n ≤ n + n := by\n  sorry", self.made["text"])
        self.assertIn("namespace Pair\ntheorem swap (p : Nat × Nat) : p.swap.swap = p := by\n  sorry\nend Pair", self.made["text"])
        self.assertNotIn("helper", self.made["text"])
        self.assertNotIn("omega", self.made["text"])

    def test_the_challenge_imports_exactly_what_the_module_does(self) -> None:
        """`import Mathlib` sent instance search elsewhere in four modules (#578)."""
        self.assertTrue(self.made["text"].startswith("import Mathlib.Order.Basic\nimport LeanFrontier.Other\n\n"))
        self.assertNotIn("import Mathlib\n", self.made["text"])

    def test_own_definitions_become_holes_except_private_ones(self) -> None:
        self.assertEqual(self.made["holes"], ["LeanFrontier.Toy.twice"])
        self.assertIn("noncomputable def twice (x : R) : R := sorry", self.made["text"])
        self.assertNotIn("hidden", self.made["text"])
        self.assertTrue(self.made["own_definitions"])
        self.assertFalse(compare.challenge("theorem a : True := trivial\n", {"a"})["own_definitions"])

    def test_the_control_differs_only_in_its_first_statement(self) -> None:
        control = compare.challenge(SOURCE, CLAIMED, control=True)["text"]
        self.assertEqual(control, self.made["text"].replace("n ≤ n + n", "n < n + n"))

    def test_the_control_module_has_a_statement_to_alter_and_no_definitions(self) -> None:
        path = ROOT / (compare.CONTROL.replace(".", "/") + ".lean")
        made = compare.challenge(path.read_text(encoding="utf-8"), set(compare.declared_entrypoints(ROOT)), control=True)
        self.assertFalse(made["own_definitions"])
        self.assertIn(" < ", made["text"])


class CompiledComparisonTests(unittest.TestCase):
    def setUp(self) -> None:
        self.text, self.theorems = compare.beside_the_original("LeanFrontier.Toy", SOURCE, CLAIMED)

    def test_the_reading_is_stated_beside_the_compiled_module(self) -> None:
        """Definitions come from the compiled module, so none is written out."""
        self.assertTrue(self.text.startswith("import Mathlib.Order.Basic\nimport LeanFrontier.Other\nimport LeanFrontier.Toy\n"))
        self.assertIn("theorem twice_le__as_read (n : Nat) : n ≤ n + n := by\n  sorry", self.text)
        self.assertIn("namespace Pair\ntheorem swap__as_read ", self.text)
        self.assertNotIn("def ", self.text)
        self.assertIn("[`LeanFrontier.Toy.twice_le, `LeanFrontier.Toy.Pair.swap]", self.text)
        self.assertEqual(self.theorems, ["LeanFrontier.Toy.twice_le", "LeanFrontier.Toy.Pair.swap"])

    def test_a_match_helper_is_compared_by_content_not_by_name(self) -> None:
        """Lean names a statement's `match` after its theorem, so
        stern-brocot-regular-continued-fraction differed only by that name."""
        self.assertIn("name.replacePrefix stated accepted", self.text)
        self.assertIn("original.value? == reading.value?.map here", self.text)

    def test_only_a_file_in_which_the_comparison_ran_passes(self) -> None:
        class Result:
            stderr = ""

            def __init__(self, returncode: int, stdout: str) -> None:
                self.returncode, self.stdout = returncode, stdout

        original = compare.run
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / "Challenge").mkdir()
            try:
                for code, stdout, expected in ((0, compare.MATCHES, "same"), (0, "", "different"), (1, compare.MATCHES, "different"),
                                               (1, f"x.lean:1:1: error: a {compare.DIFFERS}", "different")):
                    compare.run = lambda command, cwd, timeout: Result(code, stdout)
                    self.assertEqual(compare.compare_compiled(root, "toy", self.text, 1)[0], expected)
            finally:
                compare.run = original


class OutcomeTests(unittest.TestCase):
    def test_a_long_path_does_not_crowd_out_the_reason(self) -> None:
        self.assertEqual(compare.first_error(f"/{'x' * 400}.lean:1:0: error: a {compare.DIFFERS}\nerror: later"), f"error: a {compare.DIFFERS}")

    MISMATCH = "Challenge and solution theorem statement do not match: 'a'"

    def test_a_mismatch_is_told_from_a_broken_run(self) -> None:
        self.assertEqual(compare.outcome(0, {}), ("same", ""))
        self.assertEqual(compare.outcome(1, failure("compare_statements", self.MISMATCH)), ("different", f"compare_statements: {self.MISMATCH}"))
        self.assertEqual(compare.outcome(1, failure("build_solution", "error: x"))[0], "error")
        self.assertEqual(compare.outcome(2, None)[0], "error")

    def test_every_module_and_both_controls_decide_the_audit(self) -> None:
        good = {"a": {"outcome": "same", "theorems": 1},
                "control": {"outcome": "different", "detail": f"compare_statements: {self.MISMATCH}"},
                "compiled control": {"outcome": "different", "detail": f"compiled: error: a {compare.DIFFERS}"}}
        self.assertEqual(compare.problems(good), [])
        broken_file = {"outcome": "different", "detail": "compiled: error: unknown identifier"}
        for broken in ({**good, "a": {"outcome": "different"}}, {**good, "a": {"outcome": "error"}},
                       {**good, "control": {"outcome": "same"}}, {**good, "compiled control": broken_file},
                       {name: item for name, item in good.items() if name != "compiled control"}):
            self.assertEqual(len(compare.problems(broken)), 1, broken)

    def test_the_compiled_control_has_definitions_and_an_altered_statement(self) -> None:
        source = (ROOT / (compare.COMPILED_CONTROL.replace(".", "/") + ".lean")).read_text(encoding="utf-8")
        claimed = set(compare.declared_entrypoints(ROOT))
        self.assertTrue(compare.challenge(source, claimed)["own_definitions"])
        self.assertIn("≠", compare.beside_the_original(compare.COMPILED_CONTROL, source, claimed, control=True)[0])

    def test_it_refuses_to_write_into_an_ordinary_checkout(self) -> None:
        with contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit):
            compare.main(["--root", str(ROOT)])
        self.assertFalse((ROOT / "Challenge").exists())


class WorkflowTests(unittest.TestCase):
    def test_comparator_keeps_its_sandbox_and_the_job_has_no_secrets(self) -> None:
        workflow = (ROOT / ".github" / "workflows" / "compare-statements.yml").read_text()
        commands = "\n".join(line for line in workflow.splitlines() if not line.lstrip().startswith("#"))
        self.assertNotIn("no-sandbox", commands + (ROOT / "tools" / "compare_statements.py").read_text())
        self.assertIn("contents: read", workflow)
        self.assertNotIn("secrets.", workflow)


if __name__ == "__main__":
    unittest.main()
