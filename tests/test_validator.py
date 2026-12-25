from __future__ import annotations

import json
import io
import hashlib
import os
import signal
import subprocess
import time
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path

import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import frontier_validate  # noqa: E402


ACTIVE_MATHLIB_REVISION = frontier_validate.load_release_policy()["mathlib_revision"]


def metadata(identifier: str = "valid-bundle") -> str:
    return json.dumps(
        {
            "protocol_version": "0.1",
            "submission_id": identifier,
            "producer": {"type": "llm", "model": "test-model", "agent": "test-agent"},
            "origin_mode": "target_driven",
            "statement_origin": "machine",
            "proof_origin": "machine",
            "entrypoints": ["LeanFrontier.Algebra.new_result"],
            "base_mathlib_revision": ACTIVE_MATHLIB_REVISION,
            "source_context": None,
        }
    )


class PreflightHarness:
    """Base and candidate trees plus the calls every preflight test makes.

    Kept apart from the test cases so a second suite can reuse the fixture
    without also re-running the first suite's assertions.
    """

    def setUp(self) -> None:
        self.temp = tempfile.TemporaryDirectory()
        self.base = Path(self.temp.name) / "base"
        self.candidate = Path(self.temp.name) / "candidate"
        for root in (self.base, self.candidate):
            (root / "LeanFrontier" / "Algebra").mkdir(parents=True)
            (root / "Submissions").mkdir()
            (root / "lean-toolchain").write_text("leanprover/lean4:v4.37.1\n")
            (root / "LeanFrontier" / "Algebra" / "Existing.lean").write_text("namespace LeanFrontier.Algebra\nend LeanFrontier.Algebra\n")
        (self.candidate / "LeanFrontier" / "Algebra" / "New.lean").write_text(
            "namespace LeanFrontier.Algebra\n"
            "theorem new_result (n : Nat) : n ^ 2 + 2 * n + 1 = (n + 1) ^ 2 := by omega\n"
            "end LeanFrontier.Algebra\n"
        )
        (self.candidate / "Submissions" / "valid-bundle.json").write_text(metadata())

    def tearDown(self) -> None:
        self.temp.cleanup()

    def validate(self) -> tuple[int, dict[str, object]]:
        output = io.StringIO()
        with redirect_stdout(output):
            status = frontier_validate.main(["--base-dir", str(self.base), "--candidate-dir", str(self.candidate), "--preflight-only"])
        return status, json.loads(output.getvalue())

    def assert_rejected(self, expected_code: str) -> None:
        status, report = self.validate()
        self.assertEqual(status, 1)
        codes = {item["code"] for item in report["diagnostics"]}  # type: ignore[index]
        self.assertIn(expected_code, codes)


class ValidatorPreflightTests(PreflightHarness, unittest.TestCase):
    def test_valid_theorem(self) -> None:
        status, report = self.validate()
        self.assertEqual(status, 0)
        self.assertTrue(report["accepted"])

    def test_sorry_is_rejected(self) -> None:
        path = self.candidate / "LeanFrontier" / "Algebra" / "New.lean"
        path.write_text("theorem new_result : True := by sorry\n")
        self.assert_rejected("SORRY_DETECTED")

    def test_custom_axiom_is_rejected(self) -> None:
        path = self.candidate / "LeanFrontier" / "Algebra" / "New.lean"
        path.write_text("axiom bad : False\ntheorem new_result : True := True.intro\n")
        self.assert_rejected("UNAUTHORIZED_AXIOM")

    def test_code_that_runs_on_import_or_build_is_rejected(self) -> None:
        """Consumers build LeanFrontier from source and import it, so both run code.

        An `initialize` block ran arbitrary IO in any file that merely imported
        its module, and passed every earlier check.
        """
        path = self.candidate / "LeanFrontier" / "Algebra" / "New.lean"
        theorem = "theorem new_result (n : Nat) : n ^ 2 + 2 * n + 1 = (n + 1) ^ 2 := by omega\n"
        for payload in (
            'initialize do\n  IO.FS.writeFile "x" "y"\n',
            "builtin_initialize pure ()\n",
            "@[init initFn] opaque hook : Nat\n",
            "attribute [init initFn] hook\n",
            '@[extern "c_fn"] opaque native : Nat → Nat\n',
            "@[implemented_by other] def fast : Nat := 0\n",
            'run_cmd Lean.logInfo "x"\n',
            "run_elab pure ()\n",
            "run_meta pure ()\n",
            "simproc reduceFoo (foo _) := fun _ => pure .continue\n",
            "dsimproc reduceBar (bar _) := fun _ => pure .continue\n",
            "macro_rules | `(tactic| trivial) => `(tactic| rfl)\n",
            "elab_rules : tactic | `(tactic| trivial) => pure ()\n",
            "declare_syntax_cat payload\n",
        ):
            with self.subTest(payload=payload.splitlines()[0]):
                path.write_text(payload + theorem)
                self.assert_rejected("SECURITY_POLICY_VIOLATION")

    def test_ordinary_names_near_the_banned_words_are_accepted(self) -> None:
        path = self.candidate / "LeanFrontier" / "Algebra" / "New.lean"
        path.write_text(
            "namespace LeanFrontier.Algebra\n"
            "def initialSegment (n : Nat) : Nat := n\n"
            "def externalAngle (n : Nat) : Nat := n\n"
            "theorem new_result (n : Nat) : initialSegment n + externalAngle n = 2 * n := by\n"
            "  simp [initialSegment, externalAngle]; omega\n"
            "end LeanFrontier.Algebra\n"
        )
        status, report = self.validate()
        self.assertEqual(status, 0, report["diagnostics"])

    def test_an_existing_module_cannot_be_modified(self) -> None:
        """Only names of accepted results were protected, not their meaning.

        Redefining something an accepted theorem depends on kept its name
        compiling while changing what it says. Edits go through maintenance.
        """
        existing = self.candidate / "LeanFrontier" / "Algebra" / "Existing.lean"
        existing.write_text(existing.read_text() + "-- a harmless-looking edit\n")
        status, report = self.validate()
        self.assertEqual(status, 1)
        paths = {item.get("path") for item in report["diagnostics"] if item["code"] == "PATH_POLICY_VIOLATION"}  # type: ignore[union-attr]
        self.assertIn("LeanFrontier/Algebra/Existing.lean", paths)

    def test_a_branch_behind_main_gets_one_clear_diagnostic(self) -> None:
        """Diffing a stale head against a newer base blamed the submitter for main's changes.

        #248 was rejected with ten path violations (deleting another
        submission, editing the catalogue, ...) for commits it simply lacked.
        """
        (self.base / "LeanFrontier" / "Algebra" / "Landed.lean").write_text("-- merged to main meanwhile\n")
        output = io.StringIO()
        with redirect_stdout(output):
            status = frontier_validate.main(["--base-dir", str(self.base), "--candidate-dir", str(self.candidate), "--preflight-only", "--behind-by", "3"])
        report = json.loads(output.getvalue())
        self.assertEqual(status, 1)
        self.assertEqual([item["code"] for item in report["diagnostics"]], ["BRANCH_BEHIND"])
        self.assertIn("3 commit", report["diagnostics"][0]["message"])
        self.assertIn("update", report["diagnostics"][0]["message"])

    def test_an_up_to_date_branch_is_validated_normally(self) -> None:
        output = io.StringIO()
        with redirect_stdout(output):
            status = frontier_validate.main(["--base-dir", str(self.base), "--candidate-dir", str(self.candidate), "--preflight-only", "--behind-by", "0"])
        self.assertEqual(status, 0, output.getvalue())

    def test_a_local_run_detects_a_stale_branch_from_git(self) -> None:
        repo = Path(self.temp.name) / "repo"
        git = lambda *args: subprocess.run(["git", "-C", str(repo), *args], check=True, capture_output=True, text=True).stdout.strip()
        repo.mkdir()
        git("init", "-q", "-b", "main")
        git("config", "user.email", "t@example.com")
        git("config", "user.name", "t")
        (repo / "a").write_text("1\n")
        git("add", "a")
        git("commit", "-qm", "base")
        git("switch", "-qc", "topic")
        git("switch", "-q", "main")
        (repo / "b").write_text("2\n")
        git("add", "b")
        git("commit", "-qm", "moved on")
        git("switch", "-q", "topic")
        self.assertEqual(frontier_validate.commits_behind("main", repo), 1)
        git("merge", "-q", "main")
        self.assertEqual(frontier_validate.commits_behind("main", repo), 0)

    def docs_tree(self) -> None:
        for root in (self.base, self.candidate):
            (root / "docs").mkdir(exist_ok=True)
            (root / "docs" / "CONTRIBUTION-DIRECTIONS.md").write_text("# directions\n")
        (self.candidate / "LeanFrontier" / "Algebra" / "New.lean").unlink()
        (self.candidate / "Submissions" / "valid-bundle.json").unlink()

    def test_a_documentation_only_change_is_accepted_without_a_claim(self) -> None:
        """Twice a docs PR from the one external contributor was refused for not being a submission.

        `maintenance/` only routes around the submission rules for the owner, so
        a fork cannot propose documentation at all.
        """
        self.docs_tree()
        (self.candidate / "docs" / "CONTRIBUTION-DIRECTIONS.md").write_text("# directions\n\nnew target\n")
        status, report = self.validate()
        self.assertEqual(status, 0, report["diagnostics"])
        self.assertTrue(report["accepted"])
        self.assertTrue(report["observed"]["docs_only"])

    def test_a_new_documentation_file_is_accepted(self) -> None:
        self.docs_tree()
        (self.candidate / "docs" / "threat-model.md").write_text("# threat model\n")
        status, report = self.validate()
        self.assertEqual(status, 0, report["diagnostics"])

    def test_documentation_mixed_with_lean_source_is_rejected(self) -> None:
        self.docs_tree()
        (self.candidate / "docs" / "CONTRIBUTION-DIRECTIONS.md").write_text("# directions\n\nnew\n")
        (self.candidate / "LeanFrontier" / "Algebra" / "Sneak.lean").write_text("theorem sneak : True := trivial\n")
        status, report = self.validate()
        self.assertEqual(status, 1)
        self.assertFalse(report["observed"].get("docs_only"))

    def test_the_published_site_and_catalogue_are_not_documentation(self) -> None:
        """docs/website is deployed to Pages and docs/catalogue is generated."""
        for relative in ("docs/website/index.html", "docs/catalogue/index.html"):
            with self.subTest(path=relative):
                self.setUp()
                self.docs_tree()
                target = self.candidate / relative
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_text("<p>hello</p>\n")
                status, report = self.validate()
                self.assertEqual(status, 1)
                codes = {item["code"] for item in report["diagnostics"]}
                self.assertIn("PATH_POLICY_VIOLATION", codes)

    def test_documentation_may_not_delete(self) -> None:
        self.docs_tree()
        (self.candidate / "docs" / "CONTRIBUTION-DIRECTIONS.md").unlink()
        status, report = self.validate()
        self.assertEqual(status, 1)

    def test_unauthorized_path_is_rejected(self) -> None:
        (self.candidate / "README.md").write_text("payload")
        self.assert_rejected("PATH_POLICY_VIOLATION")

    def test_malformed_metadata_is_rejected(self) -> None:
        (self.candidate / "Submissions" / "valid-bundle.json").write_text("{")
        self.assert_rejected("SCHEMA_INVALID")

    def test_inactive_mathlib_revision_is_rejected(self) -> None:
        record = json.loads(metadata())
        record["base_mathlib_revision"] = "v0.0.0"
        (self.candidate / "Submissions" / "valid-bundle.json").write_text(json.dumps(record))
        self.assert_rejected("SCHEMA_INVALID")
        _, report = self.validate()
        message = next(item["message"] for item in report["diagnostics"] if item["code"] == "SCHEMA_INVALID")
        # Both revisions are named, so the fix needs no lookup.
        self.assertIn('"v0.0.0"', message)
        self.assertIn(f'"{ACTIVE_MATHLIB_REVISION}"', message)

    def test_exact_duplicate_is_rejected(self) -> None:
        path = self.candidate / "LeanFrontier" / "Algebra" / "New.lean"
        path.write_text(
            "theorem new_result (n : Nat) : n = n := rfl\n"
            "theorem another_result (n : Nat) : n = n := rfl\n"
        )
        self.assert_rejected("DUPLICATE_STATEMENT")

    def test_propositional_noise_is_rejected(self) -> None:
        path = self.candidate / "LeanFrontier" / "Algebra" / "New.lean"
        path.write_text("theorem new_result (P : Prop) : P → P := id\n")
        self.assert_rejected("TRIVIAL_BASELINE_RESULT")

    def test_permuted_family_is_rejected(self) -> None:
        path = self.candidate / "LeanFrontier" / "Algebra" / "New.lean"
        path.write_text(
            "theorem new_result (n : Nat) : n + 1 = 1 + n := by omega\n"
            "theorem swapped_result (n : Nat) : n + 2 = 2 + n := by omega\n"
            "theorem enumerated_result (n : Nat) : n + 3 = 3 + n := by omega\n"
        )
        self.assert_rejected("DEGENERATE_THEOREM_FAMILY")

    def test_family_split_across_submissions_is_rejected(self) -> None:
        """Two members accepted earlier plus one now still make a family of three."""
        accepted = (
            "theorem earlier_one (n : Nat) : n + 1 = 1 + n := by omega\n"
            "theorem earlier_two (n : Nat) : n + 2 = 2 + n := by omega\n"
        )
        for root in (self.base, self.candidate):
            (root / "LeanFrontier" / "Algebra" / "Existing.lean").write_text(accepted)
        (self.candidate / "LeanFrontier" / "Algebra" / "New.lean").write_text(
            "theorem new_result (n : Nat) : n + 3 = 3 + n := by omega\n"
        )
        self.assert_rejected("DEGENERATE_THEOREM_FAMILY")

    def test_family_below_the_threshold_across_submissions_is_accepted(self) -> None:
        accepted = "theorem earlier_one (n : Nat) : n + 1 = 1 + n := by omega\n"
        for root in (self.base, self.candidate):
            (root / "LeanFrontier" / "Algebra" / "Existing.lean").write_text(accepted)
        (self.candidate / "LeanFrontier" / "Algebra" / "New.lean").write_text(
            "theorem new_result (n : Nat) : n + 2 = 2 + n := by omega\n"
        )
        status, report = self.validate()
        self.assertEqual(status, 0, report["diagnostics"])

    def test_the_family_threshold_comes_from_policy(self) -> None:
        """The value was hardcoded as 3 while policy advertised a knob."""
        self.assertEqual(frontier_validate.load_json(frontier_validate.DEFAULT_TRIVIALITY)["family_threshold"], 3)
        source = (ROOT / "tools" / "frontier_validate.py").read_text()
        self.assertIn('triviality["family_threshold"]', source)

    def test_a_silent_kernel_recheck_kill_is_named_by_the_receiver(self) -> None:
        """The receiver ran leanchecker with the same blind fallback as the upgrade audit."""
        self.assertIn("memory", frontier_validate.silent_failure("leanchecker", "LeanFrontier.X", -9))
        source = (ROOT / "tools" / "frontier_validate.py").read_text()
        self.assertIn('silent_failure("leanchecker", module, result.returncode)', source)
        self.assertNotIn('f"leanchecker rejected {module}"', source)

    def test_the_statement_size_diagnostic_says_it_measures_the_statement(self) -> None:
        """#417 shrank its proof five times against a limit on the statement."""
        message = frontier_validate.statement_too_large("LeanFrontier.X.big", 70000, 65536)
        self.assertIn("the statement", message)
        self.assertIn("70000", message)
        self.assertIn("65536", message)
        self.assertIn("not the proof", message)

    def test_oversized_submission_is_rejected(self) -> None:
        path = self.candidate / "LeanFrontier" / "Algebra" / "New.lean"
        path.write_text("-- " + "x" * 52000)
        self.assert_rejected("RESOURCE_LIMIT_EXCEEDED")

    def test_public_audit_observation_uses_digest_not_raw_expression(self) -> None:
        canonical = "normalized elaborated expression"
        observation = frontier_validate.public_finding(
            {
                "name": "LeanFrontier.Algebra.new_result",
                "kind": "theorem",
                "axioms": ["propext"],
                "type_canonical": canonical,
            }
        )
        self.assertNotIn("type_canonical", observation)
        self.assertEqual(observation["statement_sha256"], hashlib.sha256(canonical.encode()).hexdigest())

    def test_public_audit_observation_preserves_only_type_dependencies(self) -> None:
        observation = frontier_validate.public_finding(
            {
                "name": "LeanFrontier.Algebra.new_result",
                "kind": "theorem",
                "axioms": [],
                "type_canonical": "canonical",
                "type_dependencies": ["Nat.add", "LeanFrontier.Algebra.shared", 3],
            }
        )
        self.assertEqual(observation["type_dependencies"], ["LeanFrontier.Algebra.shared", "Nat.add"])

    def test_prose_mentioning_a_trust_escape_is_not_a_rejection(self) -> None:
        path = self.candidate / "LeanFrontier" / "Algebra" / "New.lean"
        path.write_text(
            "/-- Proved without any extra axiom, and with no `sorry` left behind.\n"
            "The `elab` machinery is deliberately unused. -/\n"
            "theorem new_result (n : Nat) : n ^ 2 + 2 * n + 1 = (n + 1) ^ 2 := by omega\n"
            "-- no unsafe or macro tricks here either\n"
        )
        status, report = self.validate()
        self.assertEqual(status, 0, report["diagnostics"])
        self.assertTrue(report["accepted"])

    def test_a_trust_escape_after_a_comment_is_still_rejected(self) -> None:
        path = self.candidate / "LeanFrontier" / "Algebra" / "New.lean"
        path.write_text(
            "/- an ordinary block comment -/\n"
            "axiom bad : False\n"
            "theorem new_result : True := True.intro\n"
        )
        self.assert_rejected("UNAUTHORIZED_AXIOM")

    def test_nested_block_comments_do_not_leak_code(self) -> None:
        source = "/- outer /- inner -/ still comment: axiom -/\ntheorem t : Nat := 0\n"
        self.assertNotIn("axiom", frontier_validate.strip_comments(source))
        self.assertIn("theorem t", frontier_validate.strip_comments(source))

    def test_audit_imports_every_module_in_the_tree(self) -> None:
        """Not just the changed ones, and not via the umbrella."""
        modules = frontier_validate.modules_for(
            self.candidate, ["LeanFrontier/Algebra/New.lean", "Submissions/valid-bundle.json"]
        )
        self.assertIn("LeanFrontier.Algebra.New", modules)
        self.assertIn("LeanFrontier.Algebra.Existing", modules)
        self.assertEqual(len(modules), len(set(modules)))

    def test_audit_module_list_does_not_depend_on_the_umbrella(self) -> None:
        """A module merged but not yet in the generated umbrella is still audited."""
        recent = self.candidate / "LeanFrontier" / "Combinatorics"
        recent.mkdir(parents=True)
        (recent / "JustMerged.lean").write_text("namespace LeanFrontier.X\nend LeanFrontier.X\n")
        (self.candidate / "LeanFrontier.lean").write_text("import LeanFrontier.Algebra.Existing\n")
        modules = frontier_validate.modules_for(self.candidate, [])
        self.assertIn("LeanFrontier.Combinatorics.JustMerged", modules)

    def test_an_entrypoint_directly_under_the_prefix_is_rejected(self) -> None:
        """`LeanFrontier.foo` becomes a root-namespace name once the prefix is removed."""
        record = json.loads(metadata())
        record["entrypoints"] = ["LeanFrontier.new_result"]
        (self.candidate / "Submissions" / "valid-bundle.json").write_text(json.dumps(record))
        self.assert_rejected("SCHEMA_INVALID")

    def test_every_accepted_entrypoint_already_carries_a_namespace(self) -> None:
        """The rule is enforceable because the corpus never needed the exception."""
        for path in sorted((ROOT / "Submissions").glob("*.json")):
            for entrypoint in json.loads(path.read_text())["entrypoints"]:
                self.assertRegex(entrypoint, frontier_validate.ENTRYPOINT_RE, path.name)

    def test_only_the_submissions_own_modules_are_rechecked(self) -> None:
        """Imported modules were rechecked when they were admitted."""
        submitted = frontier_validate.submitted_modules(
            ["LeanFrontier/Algebra/New.lean", "Submissions/valid-bundle.json"]
        )
        self.assertEqual(submitted, ["LeanFrontier.Algebra.New"])
        audited = frontier_validate.modules_for(self.candidate, [])
        self.assertIn("LeanFrontier.Algebra.Existing", audited)
        self.assertNotIn("LeanFrontier.Algebra.Existing", submitted)

    def test_a_failing_kernel_recheck_is_a_rejection(self) -> None:
        calls: list[list[str]] = []

        class Result:
            returncode = 1
            stderr = "kernel rejected declaration"
            stdout = ""

        original = frontier_validate.run
        frontier_validate.run = lambda cmd, cwd, timeout: (calls.append(cmd), Result())[1]
        try:
            report = frontier_validate.Report()
            frontier_validate.kernel_recheck(
                self.candidate, ["LeanFrontier.Algebra.New"],
                {"kernel_recheck_timeout_seconds": 180}, report,
            )
        finally:
            frontier_validate.run = original
        self.assertEqual(calls[0], ["lake", "env", "leanchecker", "LeanFrontier.Algebra.New"])
        self.assertFalse(report.accepted)
        self.assertEqual(report.diagnostics[0].code, "KERNEL_RECHECK_FAILED")

    def test_a_module_with_submodules_is_rechecked_alone(self) -> None:
        """On Lean 4.36 for Linux, `leanchecker` segfaults on a module whose
        built submodules its name prefix also matches (v4.36.0 upgrade audit)."""
        tree = ["LeanFrontier.A", "LeanFrontier.A.B", "LeanFrontier.AB"]
        self.assertEqual(frontier_validate.kernel_recheck_command("LeanFrontier.A", tree),
                         ["lake", "env", "leanchecker", "--fresh", "LeanFrontier.A"])
        # `LeanFrontier.AB` is not under the prefix `LeanFrontier.A`: Lean prefixes are by component.
        self.assertEqual(frontier_validate.kernel_recheck_command("LeanFrontier.A.B", tree),
                         ["lake", "env", "leanchecker", "LeanFrontier.A.B"])
        self.assertEqual(frontier_validate.kernel_recheck_command("LeanFrontier.AB", tree),
                         ["lake", "env", "leanchecker", "LeanFrontier.AB"])
        calls: list[tuple[list[str], int]] = []

        class Result:
            returncode = 0
            stderr = stdout = ""

        original = frontier_validate.run
        frontier_validate.run = lambda cmd, cwd, timeout: (calls.append((cmd, timeout)), Result())[1]
        try:
            report = frontier_validate.Report()
            frontier_validate.kernel_recheck(
                self.candidate, ["LeanFrontier.A", "LeanFrontier.A.B"],
                {"kernel_recheck_timeout_seconds": 180, "kernel_recheck_fresh_timeout_seconds": 600}, report,
            )
        finally:
            frontier_validate.run = original
        self.assertEqual([timeout for _, timeout in calls], [600, 180])
        self.assertTrue(report.accepted)

    def replay(self, modules: list[str], constants: list[dict[str, object]], exported: str,
               check: tuple[int, str] = (0, "Lean default kernel accepts the solution\n")) -> tuple[tuple[str, str] | None, list[list[str]]]:
        """Run replay_from_export against scripted Lean tools."""
        calls: list[list[str]] = []

        def scripted(cmd, cwd, timeout, stdout=None):
            calls.append(cmd)
            if "leanexport" in cmd:
                stdout.write_text(exported, encoding="utf-8")
                return subprocess.CompletedProcess(cmd, 0, "", "")
            if "leanchecker" in cmd:
                return subprocess.CompletedProcess(cmd, check[0], check[1], "")
            return subprocess.CompletedProcess(cmd, 0, "".join(json.dumps(item) + "\n" for item in constants), "")

        original = frontier_validate.run
        frontier_validate.run = scripted
        try:
            return frontier_validate.replay_from_export(self.candidate, modules, 600, {"propext"}), calls
        finally:
            frontier_validate.run = original

    EXPORT = (
        '{"meta":{"format":{"version":"3.1.0"}}}\n'
        '{"in":1,"str":{"pre":0,"str":"A"}}\n'
        '{"in":2,"str":{"pre":1,"str":"good"}}\n'
        '{"in":3,"num":{"i":0,"pre":1}}\n'
        '{"in":4,"str":{"pre":0,"str":"propext"}}\n'
        '{"ie":0,"sort":1}\n'
        '{"axiom":{"isUnsafe":false,"levelParams":[],"name":4,"type":0}}\n'
        '{"thm":{"all":[2],"levelParams":[],"name":2,"type":0,"value":0}}\n'
        '{"inductive":{"ctors":[],"recs":[],"types":[{"name":3}]}}\n'
    )
    GOOD = {"name": ["A", "good"], "argument": "«A».«good»", "kind": "thm"}
    NUMBERED = {"name": ["A", 0], "argument": "«A».0", "kind": "inductive"}

    def test_lean_4_38_replays_from_an_export(self) -> None:
        """leanprover/lean4#16690 removed `leanchecker <Module>`, and the
        v4.38.0-rc2 trial (run 51070801360) stopped on its usage message.
        Before 4.38 the export route rejects some valid proofs (lean4#17160)."""
        for toolchain, expected in (("leanprover/lean4:v4.37.1", False), ("leanprover/lean4:v4.38.0-rc2", True),
                                    ("leanprover/lean4:v4.38.0", True), ("leanprover/lean4:v5.0.0", True),
                                    ("leanprover/lean4:nightly-2026-12-20", True)):
            (self.candidate / "lean-toolchain").write_text(toolchain + "\n", encoding="utf-8")
            self.assertEqual(frontier_validate.replays_from_export(self.candidate), expected, toolchain)

    def test_a_replay_exports_every_declaration_then_checks_it(self) -> None:
        problem, calls = self.replay(["A"], [self.GOOD, self.NUMBERED], self.EXPORT)
        self.assertIsNone(problem)
        self.assertEqual(calls[0], ["lake", "exe", "frontier-audit", "--", "--constants", "A"])
        self.assertEqual(calls[1], ["env", "LEAN_ABORT_ON_PANIC=1", "lake", "env", "leanexport", "A", "--", "«A».«good»", "«A».0"])
        self.assertEqual(calls[2][:4], ["lake", "env", "leanchecker", "--from-export"])
        self.assertFalse(Path(calls[2][4]).exists(), "the export can be hundreds of megabytes")

    def test_an_incomplete_export_is_not_a_pass(self) -> None:
        """`leanchecker` accepts an empty file, and takes an axiom's word."""
        for exported in ("", self.EXPORT.replace('"thm"', '"axiom"'), self.EXPORT.replace('"good"', '"other"')):
            problem, calls = self.replay(["A"], [self.GOOD], exported)
            self.assertIsNotNone(problem, exported)
            self.assertEqual(problem[0], "KERNEL_RECHECK_FAILED")
            self.assertIn("«A».«good»", problem[1])
            self.assertFalse(any("leanchecker" in call for call in calls))
        problem, _ = self.replay(["A"], [], self.EXPORT)
        self.assertEqual(problem[0], "KERNEL_RECHECK_FAILED", "a module list that names nothing checks nothing")

    def test_a_replay_that_rests_on_another_axiom_is_rejected(self) -> None:
        """The checker takes an axiom's word, so an unproved import would pass."""
        problem, _ = self.replay(["A"], [self.GOOD], self.EXPORT.replace('"propext"', '"sorryAx"'))
        self.assertEqual(problem[0], "UNAUTHORIZED_AXIOM")
        self.assertIn("sorryAx", problem[1])

    def test_a_replay_the_kernel_refuses_is_rejected(self) -> None:
        problem, _ = self.replay(["A"], [self.GOOD], self.EXPORT, (1, "(kernel) declaration type mismatch, 'A.good'\n"))
        self.assertEqual(problem[0], "KERNEL_RECHECK_FAILED")
        self.assertIn("type mismatch", problem[1])
        problem, _ = self.replay(["A"], [self.GOOD], self.EXPORT, (-9, ""))
        self.assertIn("memory", problem[1])

    def test_a_module_whose_copy_was_dropped_is_replayed_alone(self) -> None:
        """Two modules may hold the same theorem, and one import keeps one copy."""
        calls: list[list[str]] = []

        def scripted(cmd, cwd, timeout, stdout=None):
            calls.append(cmd)
            if stdout:
                stdout.write_text(self.EXPORT, encoding="utf-8")
            rows = [self.GOOD] + ([{"shadowed": "B"}] if cmd[-2:] == ["A", "B"] or always else [])
            return subprocess.CompletedProcess(cmd, 0, "".join(json.dumps(row) + "\n" for row in rows), "")

        original = frontier_validate.run
        frontier_validate.run = scripted
        try:
            always = False
            self.assertIsNone(frontier_validate.replay_from_export(self.candidate, ["A", "B"], 600, {"propext"}))
            self.assertEqual([call[5:call.index("--")] for call in calls if "leanexport" in call], [["A", "B"], ["B"]])
            self.assertEqual(sum("leanchecker" in call for call in calls), 2)
            always = True
            problem = frontier_validate.replay_from_export(self.candidate, ["B"], 600, {"propext"})
            self.assertEqual(problem[0], "KERNEL_RECHECK_FAILED")
        finally:
            frontier_validate.run = original

    def test_definitions_the_replay_ignores_are_not_expected(self) -> None:
        """v4.38.0-rc2 stopped writing `_unsafe_rec` definitions, and the whole
        corpus was refused for the 30 it holds (run 51084684666)."""
        source = (ROOT / "tools" / "FrontierAudit.lean").read_text(encoding="utf-8")
        self.assertIn("if info.isUnsafe || info.isPartial then continue", source)

    def test_the_receiver_replays_from_an_export_on_lean_4_38(self) -> None:
        (self.candidate / "lean-toolchain").write_text("leanprover/lean4:v4.38.0\n", encoding="utf-8")
        seen: list[tuple[list[str], int, set[str]]] = []
        original = frontier_validate.replay_from_export
        frontier_validate.replay_from_export = lambda root, modules, timeout, allowed: (
            seen.append((modules, timeout, allowed)), ("KERNEL_RECHECK_FAILED", "no"))[1]
        try:
            report = frontier_validate.Report()
            frontier_validate.kernel_recheck(self.candidate, ["A"], {"kernel_recheck_fresh_timeout_seconds": 600}, report,
                                             allowed_axioms={"propext"})
        finally:
            frontier_validate.replay_from_export = original
        self.assertEqual(seen, [(["A"], 600, {"propext"})])
        self.assertEqual([item.code for item in report.diagnostics], ["KERNEL_RECHECK_FAILED"])

    def test_a_failed_build_reports_the_lean_errors(self) -> None:
        """Lake prints elaboration errors on stdout and only a summary on stderr."""

        class Result:
            returncode = 1
            stdout = (
                "✖ [2/3] Building LeanFrontier.Algebra.New (1.4s)\n"
                "trace: .> LEAN_PATH=/candidate/.lake/build/lib/lean lean /candidate/LeanFrontier/Algebra/New.lean\n"
                "error: LeanFrontier/Algebra/New.lean:1:21: Type mismatch\n"
                "error: Lean exited with code 1\n"
            )
            stderr = "error: build failed\n"

        original = frontier_validate.run
        frontier_validate.run = lambda cmd, cwd, timeout: Result()
        try:
            report = frontier_validate.Report()
            frontier_validate.lean_audit(
                None, self.candidate, [], [], {}, {}, {"build_timeout_seconds": 300}, {}, {}, set(), report,
            )
        finally:
            frontier_validate.run = original
        self.assertEqual(report.diagnostics[0].code, "BUILD_FAILED")
        message = report.diagnostics[0].message
        self.assertIn("New.lean:1:21: Type mismatch", message)
        self.assertIn("error: build failed", message)
        self.assertNotIn("LEAN_PATH", message)

    def test_a_failed_build_reports_the_submitters_error_from_real_lake_output(self) -> None:
        """Real `lake build` output for tests/fixtures/receiver/BrokenFixture.lean.

        The error sits mid-stream: other modules keep building after it, and
        v4.34.0 linter warnings in untouched modules follow. A plain tail of
        the output lost the error entirely; the report must carry it, and
        nothing about files the submission did not change.
        """
        fixtures = ROOT / "tests" / "fixtures" / "receiver"

        class Result:
            returncode = 1
            stdout = (fixtures / "broken-build.stdout").read_text(encoding="utf-8")
            stderr = (fixtures / "broken-build.stderr").read_text(encoding="utf-8")

        self.assertNotIn("BrokenFixture.lean:7:64", Result.stdout[-2000:], "fixture no longer shows the tail problem")
        original = frontier_validate.run
        frontier_validate.run = lambda cmd, cwd, timeout: Result()
        try:
            report = frontier_validate.Report()
            frontier_validate.lean_audit(
                None, self.candidate, [], ["LeanFrontier.Algebra.BrokenFixture"], {}, {},
                {"build_timeout_seconds": 300}, {}, {}, set(), report,
            )
        finally:
            frontier_validate.run = original
        message = report.diagnostics[0].message
        self.assertEqual(report.diagnostics[0].code, "BUILD_FAILED")
        self.assertIn("error: LeanFrontier/Algebra/BrokenFixture.lean:7:64: unsolved goals", message)
        self.assertIn("⊢ a * b * 2 + a ^ 2 + b ^ 2 = a ^ 2 + b ^ 2", message)
        self.assertIn("The `ring` tactic failed to close the goal", message)
        self.assertIn("error: build failed", message)
        for noise in ("Furstenberg", "✔", "LEAN_PATH"):
            self.assertNotIn(noise, message)
        self.assertLessEqual(len(message), frontier_validate.DIAGNOSTIC_LIMIT)

    def test_a_deprecated_api_in_the_submission_is_rejected(self) -> None:
        """A deprecation is a warning today and an error after a later Mathlib upgrade.

        Every one admitted became a future break in the upgrade audit; eleven
        had to be fixed by hand in #224.
        """
        calls: list[list[str]] = []

        class Result:
            returncode = 0
            stdout = (
                "✔ [2530/2541] Built LeanFrontier.NumberTheory.SternDiatomic (2.4s)\n"
                "⚠ [2531/2541] Built LeanFrontier.Algebra.New (1.2s)\n"
                "warning: LeanFrontier/Algebra/New.lean:3:40: `if_pos` has been deprecated: Use `ite_eq_left` instead\n"
                "warning: LeanFrontier/Algebra/New.lean:1:0: 'Mathlib.Data.Real.Basic' has been deprecated: please replace this import by\n"
                "\n"
                "import Mathlib.Basic.Real.Basic\n"
                "warning: LeanFrontier/Algebra/New.lean:9:2: this tactic is never executed\n"
                "warning: LeanFrontier/Topology/Furstenberg.lean:162:25: `Set.mem_setOf_eq` has been deprecated: Use `Set.mem_ofPred_eq` instead\n"
            )
            stderr = ""

        original = frontier_validate.run
        frontier_validate.run = lambda cmd, cwd, timeout: (calls.append(cmd), Result())[1]
        try:
            report = frontier_validate.Report()
            frontier_validate.lean_audit(
                None, self.candidate, [], ["LeanFrontier.Algebra.New"], {}, {},
                {"build_timeout_seconds": 300, "kernel_recheck_timeout_seconds": 180}, {}, {}, set(), report,
            )
        finally:
            frontier_validate.run = original
        self.assertEqual([item.code for item in report.diagnostics], ["DEPRECATED_API"])
        message = report.diagnostics[0].message
        self.assertIn("`if_pos` has been deprecated: Use `ite_eq_left` instead", message)
        self.assertIn("import Mathlib.Basic.Real.Basic", message)
        self.assertNotIn("never executed", message, "only deprecations are rejected, not style lints")
        self.assertNotIn("Furstenberg", message, "another module's deprecation is not the submitter's to fix")
        self.assertEqual(calls, [["lake", "build"]], "a rejected build stops before the kernel recheck")

    def test_deprecations_elsewhere_do_not_reject_a_submission(self) -> None:
        fixtures = ROOT / "tests" / "fixtures" / "receiver"

        class Result:
            returncode = 0
            stdout = (fixtures / "broken-build.stdout").read_text(encoding="utf-8")
            stderr = ""

        self.assertIn("has been deprecated", Result.stdout)
        self.assertEqual(frontier_validate.deprecations(Result(), {"LeanFrontier/Algebra/New.lean"}), [])

    def test_undeclared_conjectures_reach_the_probes(self) -> None:
        """The probes need the submitted *modules* to find `def X : Prop := ...`.

        `lean_audit` reused the name `submitted` for the declaration names it
        compares against Mathlib, and handed those to the probes, which then
        found no conjecture to probe in either direction.
        """
        module = "LeanFrontier.Algebra.New"
        finding = {
            "name": "LeanFrontier.Algebra.new_result", "kind": "theorem", "axioms": [],
            "normalized_term_bytes": 10, "type_canonical": "00", "type_hint": "h",
        }

        class Result:
            returncode = 0
            stdout = json.dumps(finding) + "\n"
            stderr = ""

        seen: dict[str, object] = {}
        saved = {name: getattr(frontier_validate, name) for name in ("run", "mathlib_duplicates", "baseline_probes", "downstream_smoke")}
        frontier_validate.run = lambda cmd, cwd, timeout: Result()
        frontier_validate.mathlib_duplicates = lambda hints, release, report: set()
        frontier_validate.baseline_probes = lambda candidate, modules, submitted, *rest: seen.setdefault("submitted", submitted)
        frontier_validate.downstream_smoke = lambda *args: None
        try:
            report = frontier_validate.Report()
            frontier_validate.lean_audit(
                None, self.candidate, [module], [module], {}, {"entrypoints": ["LeanFrontier.Algebra.new_result"]},
                {"build_timeout_seconds": 300, "kernel_recheck_timeout_seconds": 180, "validation_timeout_seconds": 600,
                 "max_normalized_term_bytes": 65536},
                {"allowed_axioms": [], "always_reject": []}, {}, set(), report,
            )
        finally:
            for name, value in saved.items():
                setattr(frontier_validate, name, value)
        self.assertEqual(report.diagnostics, [])
        self.assertEqual(list(seen.get("submitted", [])), [module])

    def test_a_pathological_build_is_capped(self) -> None:

        class Result:
            returncode = 1
            stdout = "".join(
                f"error: LeanFrontier/Algebra/New.lean:{line}:0: unknown identifier 'x{line}'\n" for line in range(1, 20001)
            )
            stderr = "error: build failed\n"

        message = frontier_validate.lean_errors(Result(), {"LeanFrontier/Algebra/New.lean"})
        self.assertLessEqual(len(message), frontier_validate.DIAGNOSTIC_LIMIT)
        self.assertTrue(message.startswith("error: LeanFrontier/Algebra/New.lean:1:0:"), "the first error is the likeliest cause")
        self.assertIn("elided", message)

    def test_errors_elsewhere_are_kept_when_the_submitters_files_have_none(self) -> None:
        """Editing an existing module can break a module the submission did not touch."""

        class Result:
            returncode = 1
            stdout = (
                "warning: LeanFrontier/Topology/Furstenberg.lean:97:2: Try this: letI\n"
                "error: LeanFrontier/NumberTheory/MarkovTree.lean:12:4: unknown constant 'MarkovEquation.jump_pos'\n"
            )
            stderr = "error: build failed\n"

        message = frontier_validate.lean_errors(Result(), {"LeanFrontier/NumberTheory/MarkovEquation.lean"})
        self.assertIn("MarkovTree.lean:12:4: unknown constant", message)
        self.assertNotIn("Furstenberg", message)

    def test_a_failed_smoke_test_reports_the_lean_errors(self) -> None:

        class Result:
            returncode = 1
            stdout = "Client.lean:3:7: error: unknown identifier 'LeanFrontier.Algebra.new_result'\n"
            stderr = ""

        original = frontier_validate.run
        frontier_validate.run = lambda cmd, cwd, timeout: Result()
        try:
            report = frontier_validate.Report()
            frontier_validate.downstream_smoke(
                self.candidate, ["LeanFrontier.Algebra.New"], ["LeanFrontier.Algebra.new_result"], report,
            )
        finally:
            frontier_validate.run = original
        self.assertIn("unknown identifier", report.diagnostics[0].message)

    def test_a_timed_out_command_leaves_no_orphaned_grandchild(self) -> None:
        """A probe is `lake env lean`: killing only `lake` left `lean` running under PID 1.

        Orphans accumulated across probes and exhausted memory on a small host.
        """
        pidfile = self.candidate / "grandchild.pid"
        with self.assertRaises(subprocess.TimeoutExpired):
            frontier_validate.run(["sh", "-c", f"sleep 60 & echo $! > {pidfile}; wait"], self.candidate, 1)
        grandchild = int(pidfile.read_text())
        deadline = time.time() + 5
        while time.time() < deadline:
            try:
                os.kill(grandchild, 0)
            except ProcessLookupError:
                return
            time.sleep(0.1)
        os.kill(grandchild, signal.SIGKILL)
        self.fail("the timed-out command's grandchild survived")

    def test_probe_runs_are_timed_and_timeouts_counted(self) -> None:
        outcomes = iter([subprocess.TimeoutExpired(["lake"], 10), 1, 0])

        class Result:
            stdout = stderr = ""

            def __init__(self, code: int) -> None:
                self.returncode = code

        def fake_run(cmd, cwd, timeout):
            outcome = next(outcomes)
            if isinstance(outcome, Exception):
                raise outcome
            return Result(outcome)

        original = frontier_validate.run
        frontier_validate.run = fake_run
        try:
            runs: list[dict[str, object]] = []
            proved = frontier_validate.probe_goal(
                self.candidate, self.candidate / "probe.lean", ": True",
                {"baseline_probes": ["simp", "omega", "decide"], "probe_timeout_seconds": 10}, runs,
            )
        finally:
            frontier_validate.run = original
        self.assertEqual(proved, "decide")
        self.assertEqual([item["tactic"] for item in runs], ["simp", "omega", "decide"])
        self.assertEqual([item["outcome"] for item in runs], ["timeout", "failed", "closed"])
        self.assertTrue(all(isinstance(item["seconds"], float) for item in runs))

    def probe_with_lean(self, statement_code: int, statement_output: str = "") -> tuple[frontier_validate.Report, list[str]]:
        """Run `baseline_probes` on the fixture's `new_result` with a fake Lean:
        the statement check exits `statement_code`, every tactic fails."""
        seen: list[str] = []
        self.probe_sources: list[str] = []

        class Result:
            def __init__(self, code: int, stdout: str = "") -> None:
                self.returncode, self.stdout, self.stderr = code, stdout, ""

        def fake_run(cmd, cwd, timeout):
            source = Path(cmd[-1]).read_text(encoding="utf-8")
            self.probe_sources.append(source)
            lines = source.splitlines()
            tactic = lines[next(i for i, line in enumerate(lines) if line.startswith("example")) + 1].strip()
            seen.append(tactic)
            return Result(statement_code, statement_output) if tactic == "sorry" else Result(1)

        original = frontier_validate.run
        frontier_validate.run = fake_run
        report = frontier_validate.Report()
        try:
            frontier_validate.baseline_probes(
                self.candidate, ["LeanFrontier.Algebra.New"], ["LeanFrontier.Algebra.New"],
                ["LeanFrontier.Algebra.new_result"],
                {"baseline_probes": ["simp", "omega"], "probe_timeout_seconds": 10}, report,
            )
        finally:
            frontier_validate.run = original
        return report, seen

    def small_case_with_lean(self, search_output: str, confirm_code: int) -> tuple[str | None, list[str], list[dict[str, object]]]:
        """Run `small_case` with a fake Lean: the search prints `search_output`,
        the plain proof of the negation exits `confirm_code`."""
        sources: list[str] = []

        class Result:
            stderr = ""

            def __init__(self, code: int, stdout: str) -> None:
                self.returncode, self.stdout = code, stdout

        def fake_run(cmd, cwd, timeout):
            sources.append(Path(cmd[-1]).read_text(encoding="utf-8"))
            return Result(0, search_output) if "#lean_janitor" in sources[-1] else Result(confirm_code, "")

        original = frontier_validate.run
        frontier_validate.run = fake_run
        runs: list[dict[str, object]] = []
        try:
            found = frontier_validate.small_case(
                self.candidate, self.candidate / "probe.lean", ": ∀ n : ℕ, 0 < n",
                {"baseline_probes": ["simp"], "probe_timeout_seconds": 10, "small_case_seconds": 5}, runs,
                ("import A.B\nset_option autoImplicit false\nnamespace N\n", "end N\n"))
        finally:
            frontier_validate.run = original
        return found, sources, runs

    def test_a_small_case_counts_only_as_a_plain_proof_of_the_negation(self) -> None:
        output = 'p.lean:9:0: info: LEAN_JANITOR {"refuted": {"args": ["(0)"], "tactic": "norm_num"}}\n'
        found, (search, proof), runs = self.small_case_with_lean(output, 0)
        self.assertEqual(found, "exact fun h => absurd (@h (0)) (by norm_num)")
        self.assertNotIn("LeanJanitor", proof, "the proof must not depend on the search")
        self.assertIn("example : ¬(∀ n : ℕ, 0 < n) := by", proof)
        self.assertNotIn("sorry", proof)
        self.assertTrue(search.startswith("import Lean\nimport Mathlib\nimport A.B\n"), "imports come first")
        self.assertLess(search.index("end LeanJanitor"), search.index("namespace N\n"))
        self.assertEqual([run["outcome"] for run in runs], ["searched", "closed"])
        refused, _, runs = self.small_case_with_lean(output, 1)
        self.assertIsNone(refused, "a case that Lean does not confirm must not reject anything")
        self.assertEqual([run["outcome"] for run in runs], ["searched", "failed"])

    def test_no_small_case_and_garbled_output_refute_nothing(self) -> None:
        for output in ('LEAN_JANITOR {"refuted": null}', "LEAN_JANITOR {broken", ""):
            found, sources, _ = self.small_case_with_lean(output, 0)
            self.assertIsNone(found)
            self.assertEqual(len(sources), 1)

    def test_a_statement_the_baseline_cannot_state_is_not_called_inconclusive(self) -> None:
        """Field Note 24: such statements 'failed' every tactic without running one."""
        error = "probe.lean:4:29: error(lean.unknownIdentifier): Unknown identifier `LeanFrontier.Algebra.fresh`"
        report, seen = self.probe_with_lean(1, error)
        self.assertEqual(seen, ["sorry"], "tactics that cannot run should not be run")
        self.assertEqual(report.observations["baseline_triviality_probes"],
                         {"LeanFrontier.Algebra.new_result": "not elaborated"})
        (attempt,) = report.observations["baseline_probe_runs"]["by_entrypoint"]["LeanFrontier.Algebra.new_result"]
        self.assertEqual(attempt["outcome"], "not elaborated")
        self.assertEqual(attempt["error"], "Unknown identifier `LeanFrontier.Algebra.fresh`")
        self.assertTrue(report.accepted)

    def test_probes_keep_corpus_imports_and_drop_the_submissions_own(self) -> None:
        """The receiver passes every module in the tree as `modules`; only
        `submitted` is new. Dropping all of them hid `furstenbergTopology`."""
        algebra = self.candidate / "LeanFrontier" / "Algebra"
        (algebra / "Sibling.lean").write_text("namespace LeanFrontier.Algebra\nend LeanFrontier.Algebra\n")
        (algebra / "New.lean").write_text(
            "import LeanFrontier.Algebra.Existing\nimport LeanFrontier.Algebra.Sibling\n"
            + (algebra / "New.lean").read_text())
        sources: list[str] = []

        class Result:
            returncode, stdout, stderr = 1, "", ""

        def fake_run(cmd, cwd, timeout):
            sources.append(Path(cmd[-1]).read_text(encoding="utf-8"))
            return Result()

        original = frontier_validate.run
        frontier_validate.run = fake_run
        try:
            frontier_validate.baseline_probes(
                self.candidate,
                ["LeanFrontier.Algebra.Existing", "LeanFrontier.Algebra.New", "LeanFrontier.Algebra.Sibling"],
                ["LeanFrontier.Algebra.New", "LeanFrontier.Algebra.Sibling"],
                ["LeanFrontier.Algebra.new_result"],
                {"baseline_probes": ["simp"], "probe_timeout_seconds": 10}, frontier_validate.Report(),
            )
        finally:
            frontier_validate.run = original
        self.assertIn("import LeanFrontier.Algebra.Existing\n", sources[0])
        self.assertNotIn("import LeanFrontier.Algebra.Sibling", sources[0])

    def test_a_statable_goal_is_still_probed_and_inconclusive_means_tried(self) -> None:
        report, seen = self.probe_with_lean(0)
        self.assertEqual(seen, ["sorry", "simp", "omega"])
        # Stated as written: in its namespace, with no auto-bound implicits.
        for source in self.probe_sources:
            self.assertIn("set_option autoImplicit false\nnamespace LeanFrontier.Algebra\nexample (n : Nat)", source)
            self.assertTrue(source.rstrip().endswith("end LeanFrontier.Algebra"), source)
        self.assertEqual(report.observations["baseline_triviality_probes"],
                         {"LeanFrontier.Algebra.new_result": "inconclusive"})

    def test_the_ignore_set_follows_the_repository_gitignore(self) -> None:
        """A submitter running the receiver in a working tree should see what CI sees."""
        derived = frontier_validate.ignored_names(ROOT)
        for noise in (".DS_Store", "coverage.xml", ".coverage"):
            self.assertIn(noise, derived, f"{noise} is in .gitignore but the receiver still walks it")
        self.assertTrue(frontier_validate.ALWAYS_IGNORED <= derived)

    def test_the_ignore_set_comes_from_the_trusted_tree(self) -> None:
        """A candidate that could widen it could hide files from the receiver."""
        (self.candidate / ".gitignore").write_text("LeanFrontier/\nSubmissions/\n")
        changed, _ = frontier_validate.changed_paths(self.base, self.candidate)
        self.assertIn("Submissions/valid-bundle.json", changed)
        self.assertIn("LeanFrontier/Algebra/New.lean", changed)

    def test_base_cases_are_not_a_family(self) -> None:
        """Whitespace collapses before numerals, so `lucas 0` keeps its literal."""
        zero = frontier_validate.normalized_statement(" : lucas 0 = 2")
        one = frontier_validate.normalized_statement(" : lucas 1 = 1")
        self.assertNotEqual(zero, one)
        shifted_one = frontier_validate.normalized_statement("(n : Nat) : n + 1 = 1 + n")
        shifted_two = frontier_validate.normalized_statement("(n : Nat) : n + 2 = 2 + n")
        self.assertEqual(shifted_one, shifted_two)

    def test_accepted_entrypoints_are_read_from_the_base_tree(self) -> None:
        (self.base / "Submissions" / "earlier.json").write_text(
            json.dumps({"submission_id": "earlier", "entrypoints": ["LeanFrontier.Old.kept"]})
        )
        (self.base / "Submissions" / "broken.json").write_text("{ not json")
        accepted = frontier_validate.accepted_entrypoints(self.base)
        self.assertEqual(accepted, {"LeanFrontier.Old.kept"})

    def test_a_submission_removing_an_accepted_entrypoint_is_a_regression(self) -> None:
        accepted = {"LeanFrontier.Old.kept", "LeanFrontier.Old.dropped"}
        findings = {"LeanFrontier.Old.kept": {}, "LeanFrontier.New.added": {}}
        self.assertEqual(
            frontier_validate.corpus_regressions(accepted, findings),
            ["LeanFrontier.Old.dropped"],
        )

    def test_a_regression_message_states_the_total_it_elides(self) -> None:
        """Naming five of six sends a submitter back to fix the wrong number."""
        many = [f"LeanFrontier.Old.gone{n}" for n in range(7)]
        message = frontier_validate.regression_message(many)
        self.assertTrue(message.startswith("7 accepted entrypoints"), message)
        self.assertIn("and 2 more", message)
        self.assertIn("gone0", message)
        self.assertNotIn("gone6", message)

    def test_a_short_regression_message_elides_nothing(self) -> None:
        message = frontier_validate.regression_message(["LeanFrontier.Old.gone"])
        self.assertEqual(message, "1 accepted entrypoints are no longer present: [\'LeanFrontier.Old.gone\']")
        self.assertNotIn("more", message)

    def test_an_untouched_corpus_reports_no_regression(self) -> None:
        accepted = {"LeanFrontier.Old.kept"}
        findings = {"LeanFrontier.Old.kept": {}, "LeanFrontier.New.added": {}}
        self.assertEqual(frontier_validate.corpus_regressions(accepted, findings), [])

    def test_award_source_facts_mark_direct_aliases(self) -> None:
        path = self.candidate / "LeanFrontier" / "Algebra" / "New.lean"
        path.write_text("namespace LeanFrontier.Algebra\ndef alias := Existing\nend LeanFrontier.Algebra\n")
        facts = frontier_validate.declared_public_facts(self.candidate, ["LeanFrontier/Algebra/New.lean"])
        self.assertTrue(facts["LeanFrontier.Algebra.alias"]["alias"])


if __name__ == "__main__":
    unittest.main()


class LauncherArmClaimTests(PreflightHarness, unittest.TestCase):
    """The field the whole A/B depends on must survive the receiver."""

    def with_arm(self, value: object) -> None:
        claim = json.loads(metadata())
        claim["launcher_arm"] = value
        (self.candidate / "Submissions" / "valid-bundle.json").write_text(json.dumps(claim))

    def test_an_arm_is_accepted(self) -> None:
        for arm in ("A", "B", None):
            with self.subTest(arm=arm):
                self.with_arm(arm)
                status, report = self.validate()
                self.assertEqual(status, 0, report)

    def test_an_unrecognised_arm_is_rejected(self) -> None:
        self.with_arm("C")
        self.assert_rejected("SCHEMA_INVALID")

    def test_an_invented_field_is_still_rejected(self) -> None:
        """Permitting one optional key must not open the record to any key."""
        claim = json.loads(metadata())
        claim["smuggled"] = "value"
        (self.candidate / "Submissions" / "valid-bundle.json").write_text(json.dumps(claim))
        self.assert_rejected("SCHEMA_INVALID")


CONJECTURE_MODULE = (
    "namespace LeanFrontier.Algebra\n"
    "/-- Stated, not proved. -/\n"
    "def collatz_bounded : Prop := ∀ n : Nat, 0 < n → ∃ k, k ≥ n\n"
    "end LeanFrontier.Algebra\n"
)


def conjecture_metadata(identifier: str = "valid-bundle", entrypoints: list[str] | None = None, agent: str = "test-agent") -> str:
    record = json.loads(metadata(identifier))
    record["producer"]["agent"] = agent
    record["entrypoints"] = entrypoints or ["LeanFrontier.Algebra.collatz_bounded"]
    return json.dumps(record)


class ConjectureParsingTests(unittest.TestCase):
    """A conjecture is `def NAME : Prop := P`; it asserts nothing and needs no sorry."""

    def setUp(self) -> None:
        self.temp = tempfile.TemporaryDirectory()
        self.path = Path(self.temp.name) / "Module.lean"

    def tearDown(self) -> None:
        self.temp.cleanup()

    def test_a_prop_valued_definition_is_a_conjecture(self) -> None:
        self.path.write_text(CONJECTURE_MODULE)
        self.assertEqual(frontier_validate.declared_conjectures(self.path), {"collatz_bounded"})

    def test_an_ordinary_definition_is_not_a_conjecture(self) -> None:
        self.path.write_text("def double (n : Nat) : Nat := 2 * n\n")
        self.assertEqual(frontier_validate.declared_conjectures(self.path), set())

    def test_prose_mentioning_prop_is_not_a_conjecture(self) -> None:
        self.path.write_text("/-- We could def foo : Prop := True here, but do not. -/\ntheorem t : True := trivial\n")
        self.assertEqual(frontier_validate.declared_conjectures(self.path), set())

    def test_a_conjecture_is_counted_as_a_stated_proposition(self) -> None:
        """Otherwise a sweep of near-identical conjectures evades family detection."""
        self.path.write_text(CONJECTURE_MODULE)
        names = {name for name, _ in frontier_validate.declared_statements(self.path)}
        self.assertIn("collatz_bounded", names)
        body = dict(frontier_validate.declared_statements(self.path))["collatz_bounded"]
        # Shaped like a theorem's body so one probe and one normalizer serve both.
        self.assertTrue(body.startswith(": "), body)


class StatementExtractionTests(unittest.TestCase):
    """Every textual check and the baseline probes read statements through
    `declared_statements`. A theorem it misses is checked by none of them."""

    MODULE = """namespace LeanFrontier.Toy

theorem first (n : Nat) : n + 0 = n := by simp

theorem by_cases : ∀ n : Nat, 0 < n + 1
  | 0 => by decide
  | n + 1 => by
    have h := by_cases n
    omega

theorem Pair.swap_swap (p : Nat × Nat) : p.swap.swap = p := rfl

theorem primed' : True := trivial

theorem by_match (l : List Nat) :
    l.length =
      match l with
      | [] => 0
      | _ :: t => t.length + 1 := by
  cases l <;> rfl

theorem named (n : Nat) : Nat.add (n := n) (m := 0) = n := rfl

theorem with_let (k : Nat) :
    let p := k + 1
    p = k + 1 := by
  rfl

def Open : Prop := ∀ n : Nat, n = n

private theorem helper_after : True := trivial

end LeanFrontier.Toy
"""

    def setUp(self) -> None:
        self.temp = tempfile.TemporaryDirectory()
        self.path = Path(self.temp.name) / "LeanFrontier" / "Toy.lean"
        self.path.parent.mkdir()
        self.path.write_text(self.MODULE)
        self.statements = dict(frontier_validate.declared_statements(self.path))

    def tearDown(self) -> None:
        self.temp.cleanup()

    def test_a_proof_by_pattern_matching_is_a_statement(self) -> None:
        """Found on 4 October: two accepted entrypoints of this shape were never probed."""
        self.assertEqual(" ".join(self.statements["by_cases"].split()), ": ∀ n : Nat, 0 < n + 1")

    def test_dotted_and_primed_names_are_whole(self) -> None:
        self.assertEqual(self.statements["Pair.swap_swap"].strip(), "(p : Nat × Nat) : p.swap.swap = p")
        self.assertIn("primed'", self.statements)

    def test_a_match_inside_a_statement_keeps_its_alternatives(self) -> None:
        """Lean reads alternatives after `with` as part of the match (#479)."""
        statement = " ".join(self.statements["by_match"].split())
        self.assertTrue(statement.endswith("| _ :: t => t.length + 1"), statement)

    def test_a_let_inside_a_statement_owns_its_own_binding(self) -> None:
        """Three Stern-Brocot statements were cut at `let p :=`."""
        self.assertEqual(" ".join(self.statements["with_let"].split()), "(k : Nat) : let p := k + 1 p = k + 1")

    def test_a_conjecture_ends_before_a_private_declaration(self) -> None:
        """The Markov uniqueness conjecture's body ran on into a private proof."""
        self.assertEqual(self.statements["Open"], ": ∀ n : Nat, n = n")

    def test_a_named_argument_does_not_end_a_statement(self) -> None:
        self.assertEqual(self.statements["named"].strip(), "(n : Nat) : Nat.add (n := n) (m := 0) = n")

    def test_a_probe_states_the_goal_in_its_own_namespace_and_opens(self) -> None:
        """Stated bare, corpus names did not resolve and became auto-bound
        variables, so the probes tried a more general statement (#489)."""
        path = Path(self.temp.name) / "Opens.lean"
        path.write_text(
            "import Mathlib.Data.Finset.Basic\nimport LeanFrontier.Other\n"
            "open Finset\nnamespace LeanFrontier.Toy\nopen Nat in\ntheorem helper : True := trivial\n"
            "local notation \"𝕀\" => Set.Icc (0 : Nat) 1\n"
            "section\nvariable (k : Nat)\nend\nvariable {α : Type}\n  [Inhabited α]\n"
            "theorem Pair.swap_twice (p : Nat × Nat) : p.swap.swap = p := rfl\nend LeanFrontier.Toy\n")
        goals = frontier_validate.statement_goals(path)
        _, (header, footer) = goals["LeanFrontier.Toy.Pair.swap_twice"]
        # The module's own imports, not the whole corpus: `open Polynomial` inside
        # a LeanFrontier namespace must not find the corpus's LeanFrontier.Polynomial.
        # The closed section's `variable (k : Nat)` is out of scope; `open Nat in`
        # applied to one line.
        # Lines keep their place: `open Finset` precedes the namespace, as in the
        # source, so it opens Mathlib's Finset and not a corpus namespace.
        self.assertEqual(header, "import Mathlib.Data.Finset.Basic\nimport LeanFrontier.Other\n"
                                 "set_option autoImplicit false\nopen Finset\nnamespace LeanFrontier.Toy\n"
                                 "local notation \"𝕀\" => Set.Icc (0 : Nat) 1\n"
                                 "variable {α : Type}\n  [Inhabited α]\nnamespace Pair\n")
        source = frontier_validate.probe_source(" : True", "trivial", (header, footer))
        self.assertTrue(source.startswith("import Mathlib\nimport Mathlib.Data.Finset.Basic\n"), source)
        self.assertNotIn("import LeanFrontier\n", source)
        self.assertEqual(footer, "end Pair\nend LeanFrontier.Toy\n")

    def test_a_module_system_file_keeps_its_imports_and_sections(self) -> None:
        """`public import` and `public section` (#558) were read as nothing:
        the corpus import was dropped from the probe, and the section's `end`
        closed the namespace."""
        path = Path(self.temp.name) / "Public.lean"
        path.write_text(
            "module\n\npublic import Mathlib.Combinatorics.SimpleGraph.Clique\npublic import LeanFrontier.Other\n"
            "namespace LeanFrontier.Toy\n@[expose] public section\nvariable {n : Nat}\n"
            "theorem early : n = n := rfl\nend\nnoncomputable section\n"
            "theorem late (m : Nat) : m = m := rfl\nend\nend LeanFrontier.Toy\n")
        goals = frontier_validate.statement_goals(path)
        _, (header, footer) = goals["LeanFrontier.Toy.early"]
        self.assertEqual(header, "import Mathlib.Combinatorics.SimpleGraph.Clique\nimport LeanFrontier.Other\n"
                                 "set_option autoImplicit false\nnamespace LeanFrontier.Toy\nsection\nvariable {n : Nat}\n")
        self.assertEqual(footer, "end\nend LeanFrontier.Toy\n")
        # The first section's `end` closed it, not the namespace, and took its variable with it.
        _, (header, footer) = goals["LeanFrontier.Toy.late"]
        self.assertTrue(header.endswith("namespace LeanFrontier.Toy\nsection\n"), header)
        self.assertEqual(footer, "end\nend LeanFrontier.Toy\n")

    def test_entrypoints_are_matched_by_their_declared_name(self) -> None:
        entrypoints = ["LeanFrontier.Toy.by_cases", "LeanFrontier.Toy.Pair.swap_swap", "LeanFrontier.Toy.primed'"]
        bodies = frontier_validate.entrypoint_bodies(Path(self.temp.name), ["LeanFrontier.Toy"], entrypoints)
        self.assertEqual(sorted(bodies), sorted(entrypoints))


class ConjectureQuotaTests(PreflightHarness, unittest.TestCase):
    """Stating is nearly free and proving is hard, so the cheap act is tied to
    the expensive one."""

    def landed(self, root: Path, identifier: str, source: str, entrypoints: list[str], agent: str = "test-agent") -> None:
        (root / "LeanFrontier" / "Algebra" / f"{identifier}.lean").write_text(source)
        (root / "Submissions" / f"{identifier}.json").write_text(
            conjecture_metadata(identifier, entrypoints, agent))

    def propose_conjecture(self) -> None:
        (self.candidate / "LeanFrontier" / "Algebra" / "New.lean").write_text(CONJECTURE_MODULE)
        (self.candidate / "Submissions" / "valid-bundle.json").write_text(conjecture_metadata())

    def test_a_producer_with_no_accepted_theorem_may_state_none(self) -> None:
        self.propose_conjecture()
        self.assert_rejected("CONJECTURE_QUOTA_EXCEEDED")

    def test_one_accepted_theorem_allows_one_conjecture(self) -> None:
        source = "namespace LeanFrontier.Algebra\ntheorem landed (n : Nat) : n = n := rfl\nend LeanFrontier.Algebra\n"
        for root in (self.base, self.candidate):
            self.landed(root, "earlier", source, ["LeanFrontier.Algebra.landed"])
        self.propose_conjecture()
        status, report = self.validate()
        self.assertEqual(status, 0, report)

    def test_an_unresolved_conjecture_consumes_the_allowance(self) -> None:
        theorem = "namespace LeanFrontier.Algebra\ntheorem landed (n : Nat) : n = n := rfl\nend LeanFrontier.Algebra\n"
        held = "namespace LeanFrontier.Algebra\ndef already_open : Prop := ∀ n : Nat, n = n\nend LeanFrontier.Algebra\n"
        for root in (self.base, self.candidate):
            self.landed(root, "earlier", theorem, ["LeanFrontier.Algebra.landed"])
            self.landed(root, "held", held, ["LeanFrontier.Algebra.already_open"])
        self.propose_conjecture()
        self.assert_rejected("CONJECTURE_QUOTA_EXCEEDED")

    def test_resolving_a_conjecture_returns_the_allowance(self) -> None:
        """The contract's resolution shape is `theorem name : ConjectureName := ...`.

        No other accepted theorem: the resolving theorem is itself the one
        allowance, so this passes only if the resolution is recognised.
        """
        held = "namespace LeanFrontier.Algebra\ndef already_open : Prop := ∀ n : Nat, n = n\nend LeanFrontier.Algebra\n"
        proof = "namespace LeanFrontier.Algebra\ntheorem already_open_holds : already_open := fun _ => rfl\nend LeanFrontier.Algebra\n"
        for root in (self.base, self.candidate):
            self.landed(root, "held", held, ["LeanFrontier.Algebra.already_open"])
            self.landed(root, "resolution", proof, ["LeanFrontier.Algebra.already_open_holds"])
        self.propose_conjecture()
        status, report = self.validate()
        self.assertEqual(status, 0, report)

    def test_a_resolution_written_across_lines_returns_the_allowance(self) -> None:
        """The first real resolution put its qualified type on the next line."""
        held = "namespace LeanFrontier.Algebra\ndef already_open : Prop := ∀ n : Nat, n = n\nend LeanFrontier.Algebra\n"
        proof = (
            "namespace LeanFrontier.Algebra\n"
            "theorem alreadyOpen :\n"
            "    LeanFrontier.Algebra.already_open := by\n"
            "  intro n\n  rfl\n"
            "end LeanFrontier.Algebra\n"
        )
        for root in (self.base, self.candidate):
            self.landed(root, "held", held, ["LeanFrontier.Algebra.already_open"])
            self.landed(root, "resolution", proof, ["LeanFrontier.Algebra.alreadyOpen"])
        self.propose_conjecture()
        status, report = self.validate()
        self.assertEqual(status, 0, report)

    def test_an_undeclared_conjecture_still_counts(self) -> None:
        """Otherwise the quota and both probes are opt-in.

        A conjecture that is not named in `entrypoints` still lands in the
        corpus and is still importable by later submissions, so a producer
        who simply omits it would face no quota and no probing.
        """
        module = (
            "namespace LeanFrontier.Algebra\n"
            "def quietly_stated : Prop := \u2200 n : Nat, n = n\n"
            "theorem declared (n : Nat) : n + 0 = n := rfl\n"
            "end LeanFrontier.Algebra\n"
        )
        (self.candidate / "LeanFrontier" / "Algebra" / "New.lean").write_text(module)
        claim = json.loads(conjecture_metadata())
        claim["entrypoints"] = ["LeanFrontier.Algebra.declared"]
        (self.candidate / "Submissions" / "valid-bundle.json").write_text(json.dumps(claim))
        self.assert_rejected("CONJECTURE_QUOTA_EXCEEDED")

    def test_the_quota_is_per_producer(self) -> None:
        theorem = "namespace LeanFrontier.Algebra\ntheorem landed (n : Nat) : n = n := rfl\nend LeanFrontier.Algebra\n"
        for root in (self.base, self.candidate):
            self.landed(root, "earlier", theorem, ["LeanFrontier.Algebra.landed"], agent="someone-else")
        self.propose_conjecture()
        self.assert_rejected("CONJECTURE_QUOTA_EXCEEDED")
