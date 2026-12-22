from __future__ import annotations

import contextlib
import io
import json
import tempfile
import unittest
from pathlib import Path

import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "tools"))
import audit_mathlib_upgrade  # noqa: E402
from mathlib_release import NOW_IN_MATHLIB, ReleasePolicyError, load_now_in_mathlib, load_release_policy, write_release_policy  # noqa: E402
import validate_mathlib_upgrade  # noqa: E402


class MathlibReleasePolicyTests(unittest.TestCase):
    def test_current_policy_selects_its_exact_index_name(self) -> None:
        policy = load_release_policy()
        self.assertEqual(policy["fingerprint_index"], f"mathlib-fingerprints-{policy['mathlib_revision']}.json")
        self.assertTrue((ROOT / "policy" / policy["fingerprint_index"]).is_file())

    def test_rejects_mismatched_release_tag(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "release.json"
            path.write_text(json.dumps({
                "policy_version": "0.1", "source_release_tag": "v1.2.3", "mathlib_revision": "v1.2.4",
                "lean_toolchain": "leanprover/lean4:v1.2.3", "fingerprint_index": "mathlib-fingerprints-v1.2.4.json",
            }))
            with self.assertRaises(ReleasePolicyError):
                load_release_policy(path)

    def test_write_policy_is_self_consistent(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "release.json"
            write_release_policy(path, mathlib_revision="v9.8.7", lean_toolchain="leanprover/lean4:v9.8.7")
            self.assertEqual(load_release_policy(path)["fingerprint_index"], "mathlib-fingerprints-v9.8.7.json")


class MathlibCollisionTests(unittest.TestCase):
    def test_new_mathlib_exact_match_blocks_upgrade(self) -> None:
        entrypoints = {"LeanFrontier.Example.result": "example-submission"}
        findings = {"LeanFrontier.Example.result": {"type_hint": "hint", "type_canonical": "canonical"}}
        digest = audit_mathlib_upgrade.fingerprint(findings["LeanFrontier.Example.result"])
        collisions = audit_mathlib_upgrade.find_collisions(entrypoints, findings, {"hint": {digest}})
        self.assertEqual(collisions[0]["submission_id"], "example-submission")
        self.assertEqual(collisions[0]["entrypoint"], "LeanFrontier.Example.result")

    def test_missing_audited_entrypoint_is_an_error(self) -> None:
        with self.assertRaises(ValueError):
            audit_mathlib_upgrade.find_collisions({"LeanFrontier.Missing": "submission"}, {}, {})


class NowInMathlibTests(unittest.TestCase):
    """Mathlib v4.37 gained euler_quadrilateral after it was accepted here."""

    ENTRY = {"entrypoint": "LeanFrontier.Toy.a", "submission_id": "toy", "mathlib_name": "Toy.a'",
             "first_release": "v4.37.0", "mathlib_pull_request": 1, "recorded": "2026-12-22"}

    def load(self, theorems: object) -> list[dict[str, object]]:
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / NOW_IN_MATHLIB
            path.parent.mkdir()
            path.write_text(json.dumps({"policy_version": "0.1", "theorems": theorems}))
            return load_now_in_mathlib(Path(directory))

    def test_only_a_recorded_collision_is_let_through(self) -> None:
        listed = {"entrypoint": "LeanFrontier.Toy.a", "submission_id": "toy", "statement_sha256": "x"}
        new = {"entrypoint": "LeanFrontier.Toy.b", "submission_id": "toy", "statement_sha256": "y"}
        reused = {**listed, "submission_id": "another-claim"}
        recorded, undecided = audit_mathlib_upgrade.split_recorded([listed, new, reused], [self.ENTRY])
        self.assertEqual(recorded, [{**listed, "mathlib_name": "Toy.a'"}])
        self.assertEqual(undecided, [new, reused])

    def test_lean_is_asked_whether_the_two_statements_agree(self) -> None:
        client = audit_mathlib_upgrade.same_statement_client([{"entrypoint": "LeanFrontier.Toy.a", "mathlib_name": "Toy.a'"}])
        self.assertIn("example : type_of% @LeanFrontier.Toy.a := @Toy.a'\n", client)

    def test_a_malformed_record_is_an_error_and_a_missing_file_is_not(self) -> None:
        self.assertEqual(len(self.load([self.ENTRY])), 1)
        for broken in ("not a list", [{**self.ENTRY, "mathlib_name": "a\n#eval 1"}], [{**self.ENTRY, "first_release": "soon"}],
                       [self.ENTRY, self.ENTRY], [{"entrypoint": "LeanFrontier.Toy.a"}]):
            with self.assertRaises(ReleasePolicyError):
                self.load(broken)
        with tempfile.TemporaryDirectory() as directory:
            self.assertEqual(load_now_in_mathlib(Path(directory)), [])

    def test_every_recorded_theorem_is_an_accepted_one(self) -> None:
        accepted = audit_mathlib_upgrade.accepted_entrypoints(ROOT)
        for item in load_now_in_mathlib(ROOT):
            self.assertEqual(accepted.get(item["entrypoint"]), item["submission_id"])


class MathlibUpgradePathTests(unittest.TestCase):
    def write_tree(self, root: Path, *, revision: str, index: str, accepted: bool = True) -> None:
        (root / "policy" / "mathlib-upgrades").mkdir(parents=True)
        (root / "lean-toolchain").write_text(f"leanprover/lean4:{revision}\n")
        (root / "lakefile.toml").write_text(f'rev = "{revision}"\n')
        (root / "lake-manifest.json").write_text("{}\n")
        (root / "policy" / "mathlib-release.json").write_text(json.dumps({
            "policy_version": "0.1", "source_release_tag": revision, "mathlib_revision": revision,
            "lean_toolchain": f"leanprover/lean4:{revision}", "fingerprint_index": index,
        }))
        (root / "policy" / index).write_text("{}\n")
        (root / "policy" / "mathlib-upgrades" / f"{revision}.json").write_text(json.dumps({
            "mathlib_revision": revision, "accepted": accepted,
            "code": "ACCEPTED" if accepted else "MATHLIB_UPSTREAM_COLLISION", "collisions": [] if accepted else [{}],
        }))

    def test_upgrade_path_accepts_only_the_replaced_index_and_evidence(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            base, candidate = Path(directory) / "base", Path(directory) / "candidate"
            self.write_tree(base, revision="v1.0.0", index="mathlib-fingerprints-v1.0.0.json")
            self.write_tree(candidate, revision="v1.0.1", index="mathlib-fingerprints-v1.0.1.json")
            (candidate / "lake-manifest.json").write_text('{"mathlib":"new"}\n')
            (candidate / "policy" / "mathlib-upgrades" / "v1.0.0.json").write_bytes(
                (base / "policy" / "mathlib-upgrades" / "v1.0.0.json").read_bytes()
            )
            self.assertEqual(validate_mathlib_upgrade.main(["--base", str(base), "--candidate", str(candidate)]), 0)

    def test_upgrade_path_rejects_collision_evidence(self) -> None:
        with tempfile.TemporaryDirectory() as directory:
            base, candidate = Path(directory) / "base", Path(directory) / "candidate"
            self.write_tree(base, revision="v1.0.0", index="mathlib-fingerprints-v1.0.0.json")
            self.write_tree(candidate, revision="v1.0.1", index="mathlib-fingerprints-v1.0.1.json", accepted=False)
            (candidate / "lake-manifest.json").write_text('{"mathlib":"new"}\n')
            (candidate / "policy" / "mathlib-upgrades" / "v1.0.0.json").write_bytes(
                (base / "policy" / "mathlib-upgrades" / "v1.0.0.json").read_bytes()
            )
            with self.assertRaises(ValueError):
                validate_mathlib_upgrade.main(["--base", str(base), "--candidate", str(candidate)])

    def test_a_corpus_build_failure_reports_the_lean_errors(self) -> None:
        """Lake prints elaboration errors on stdout and only a summary on stderr."""

        class Result:
            returncode = 1
            stdout = "error: LeanFrontier/Algebra/Binomial.lean:9:2: unknown constant 'Nat.choose_symm_diff'\n"
            stderr = "error: build failed\n"

        original = audit_mathlib_upgrade.run
        audit_mathlib_upgrade.run = lambda command, *, cwd, timeout: Result()
        try:
            with tempfile.TemporaryDirectory() as directory:
                report = Path(directory) / "upgrade.json"
                status = audit_mathlib_upgrade.main(["--root", str(ROOT), "--report", str(report)])
                result = json.loads(report.read_text())
        finally:
            audit_mathlib_upgrade.run = original
        self.assertEqual(status, 1)
        self.assertEqual(result["code"], "BUILD_FAILED")
        self.assertIn("unknown constant 'Nat.choose_symm_diff'", result["error"])

    def test_a_rejected_upgrade_says_why_in_the_log(self) -> None:
        """The report lives in the container's output; the log must carry the verdict too."""

        class Result:
            returncode = 1
            stdout = "error: LeanFrontier/Algebra/Binomial.lean:9:2: unknown constant 'Nat.choose_symm_diff'\n"
            stderr = "error: build failed\n"

        original = audit_mathlib_upgrade.run
        audit_mathlib_upgrade.run = lambda command, *, cwd, timeout: Result()
        stderr = io.StringIO()
        try:
            with tempfile.TemporaryDirectory() as directory, contextlib.redirect_stderr(stderr):
                audit_mathlib_upgrade.main(["--root", str(ROOT), "--report", str(Path(directory) / "upgrade.json")])
        finally:
            audit_mathlib_upgrade.run = original
        self.assertIn("BUILD_FAILED", stderr.getvalue())
        self.assertIn("Nat.choose_symm_diff", stderr.getvalue())

    def test_a_silent_kernel_recheck_kill_is_named(self) -> None:
        """leanchecker killed for memory prints nothing; the report must still say so."""
        message = audit_mathlib_upgrade.silent_failure("leanchecker", "LeanFrontier.X", -9)
        self.assertIn("signal 9", message)
        self.assertIn("memory", message)
        self.assertIn("signal 9", audit_mathlib_upgrade.silent_failure("leanchecker", "LeanFrontier.X", 137))
        self.assertIn("exited 1", audit_mathlib_upgrade.silent_failure("leanchecker", "LeanFrontier.X", 1))

    def test_a_family_too_big_for_the_container_is_rechecked_alone(self) -> None:
        """A growing family changes how it is checked instead of killing an
        upgrade for memory, as MarkovTree did in a 6 GB container (#423, #429)."""
        limit = audit_mathlib_upgrade.FAMILY_LIMIT
        family = ["LeanFrontier.A", *(f"LeanFrontier.A.M{n}" for n in range(limit + 1))]
        command = audit_mathlib_upgrade.kernel_recheck_command
        self.assertNotIn("--fresh", command("LeanFrontier.A", family[:-1], limit))
        self.assertIn("--fresh", command("LeanFrontier.A", family, limit))

    def test_the_audit_container_has_room_for_the_kernel_recheck(self) -> None:
        """Raised from 6 GB when MarkovTree's family recheck peaked near 8 GB
        (#423); it peaks at 8.3 GB on Lean 4.37. FAMILY_LIMIT assumes 12."""
        for name in ("mathlib-upgrade.yml", "test.yml"):
            workflow = (ROOT / ".github" / "workflows" / name).read_text()
            self.assertNotIn("--memory 6g", workflow, name)
            self.assertIn("--memory 12g", workflow, name)

    def test_the_upgrade_workflow_keeps_the_evidence_of_a_rejection(self) -> None:
        workflow = (ROOT / ".github" / "workflows" / "mathlib-upgrade.yml").read_text()
        self.assertIn('--report "/output/upgrade.json" || status=$?', workflow)
        self.assertIn("::error::upgrade audit rejected", workflow)
        self.assertIn("if: always() && steps.release.outputs.upgrade == 'true'", workflow)
        self.assertIn("actions/upload-artifact@v7", workflow)

    def test_upgrade_audit_reports_corpus_deprecations_without_blocking(self) -> None:
        source = (ROOT / "tools" / "audit_mathlib_upgrade.py").read_text()
        self.assertIn('"corpus_deprecations": deprecated', source)
        self.assertIn("sorted(deprecations(build, corpus_files))", source)
        self.assertNotIn("DEPRECATED_API", source, "an upgrade must not be blocked by deprecations")

    def test_upgrade_audit_rechecks_the_corpus_against_the_kernel(self) -> None:
        """A release bump must not land with proofs nobody re-verified."""
        source = (ROOT / "tools" / "audit_mathlib_upgrade.py").read_text()
        self.assertIn("kernel_recheck_command(module, modules, FAMILY_LIMIT)", source)
        self.assertEqual(audit_mathlib_upgrade.kernel_recheck_command("LeanFrontier.X", ["LeanFrontier.X"])[:3],
                         ["lake", "env", "leanchecker"])
        self.assertIn("def corpus_modules", source)
        self.assertIn('"kernel_recheck": "pass"', source)
