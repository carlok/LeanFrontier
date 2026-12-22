from __future__ import annotations

import sys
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


class OutcomeTests(unittest.TestCase):
    def test_a_mismatch_is_a_failure_unless_own_definitions_can_explain_it(self) -> None:
        report = failure("compare_statements", "Challenge and solution theorem statement do not match: 'a'")
        self.assertEqual(compare.outcome(1, report, False)[0], "different")
        self.assertEqual(compare.outcome(1, report, True)[0], "not comparable")

    def test_a_broken_run_is_an_error_whatever_the_module_defines(self) -> None:
        self.assertEqual(compare.outcome(2, None, True)[0], "error")
        self.assertEqual(compare.outcome(1, failure("build_solution", "error: x"), True)[0], "error")
        self.assertEqual(compare.outcome(0, {}, False)[0], "same")

    def test_the_audit_fails_on_a_difference_an_error_or_an_accepted_control(self) -> None:
        good = {"a": {"outcome": "same", "theorems": 1}, "b": {"outcome": "not comparable", "theorems": 1},
                "control": {"outcome": "different", "theorems": 1}}
        self.assertEqual(compare.problems(good), [])
        for broken in ({**good, "a": {"outcome": "different", "theorems": 1}}, {**good, "a": {"outcome": "error", "theorems": 1}},
                       {**good, "control": {"outcome": "same", "theorems": 1}}, {k: v for k, v in good.items() if k != "control"}):
            self.assertEqual(len(compare.problems(broken)), 1, broken)

    def test_it_refuses_to_write_into_an_ordinary_checkout(self) -> None:
        with self.assertRaises(SystemExit):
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
