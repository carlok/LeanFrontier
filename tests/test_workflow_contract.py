from __future__ import annotations

import json
import pathlib
import re
import unittest
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
WORKFLOW = (ROOT / ".github" / "workflows" / "validate-submission.yml").read_text()
SYNC_WORKFLOW = (ROOT / ".github" / "workflows" / "sync-umbrella.yml").read_text()
CATALOGUE_WORKFLOW = (ROOT / ".github" / "workflows" / "sync-catalogue.yml").read_text()
REJECTIONS_WORKFLOW = (ROOT / ".github" / "workflows" / "collect-rejections.yml").read_text()
OBSERVATION_WORKFLOW = (ROOT / ".github" / "workflows" / "record-observation.yml").read_text()
PAGES_WORKFLOW = (ROOT / ".github" / "workflows" / "deploy-pages.yml").read_text()
UPGRADE_WORKFLOW = (ROOT / ".github" / "workflows" / "mathlib-upgrade.yml").read_text()
RECONCILE_WORKFLOW = (ROOT / ".github" / "workflows" / "reconcile-generated.yml").read_text()
AUTO_MERGE_WORKFLOW = (ROOT / ".github" / "workflows" / "auto-merge.yml").read_text()
DOCKERFILE = (ROOT / "tools" / "Dockerfile.validator").read_text()
LAKEFILE = (ROOT / "lakefile.toml").read_text()

# The generators authenticate as this app rather than as github-actions[bot];
# a pull request opened with GITHUB_TOKEN never triggers the checks the
# ruleset requires of it.
GENERATOR_BOT = "leanfrontier-receiver[bot]"
# `lake exe cache get` exits 0 even when the Mathlib cache is missing files, as
# it was for Mathlib.Probability.Kernel.Invariance at v4.34.0. The build that
# follows compiles whatever the download left out, and is a no-op otherwise.
FETCH_AND_FILL = "sh -c 'lake update && lake exe cache get && lake build Mathlib'"
MATHLIB_WORKFLOWS = {
    name: (ROOT / ".github" / "workflows" / name).read_text()
    for name in ("validate-submission.yml", "mathlib-upgrade.yml", "test.yml", "build-mathlib-index.yml")
}


class WorkflowContractTests(unittest.TestCase):
    """Static checks for properties GitHub Actions cannot exercise locally."""

    def test_pr_receiver_uses_separate_trusted_and_candidate_checkouts(self) -> None:
        self.assertIn("pull_request:", WORKFLOW)
        self.assertIn("github.event.pull_request.base.sha", WORKFLOW)
        self.assertIn("github.event.pull_request.head.sha", WORKFLOW)
        self.assertIn("path: trusted", WORKFLOW)
        self.assertIn("path: candidate", WORKFLOW)
        self.assertGreaterEqual(WORKFLOW.count("persist-credentials: false"), 2)

    def test_a_stale_pull_request_is_named_as_stale(self) -> None:
        self.assertIn("compare/$BASE_SHA...$HEAD_SHA\" --jq .behind_by", WORKFLOW)
        self.assertIn('--behind-by "$BEHIND_BY"', WORKFLOW)
        self.assertIn("GH_TOKEN: ${{ github.token }}", WORKFLOW)
        # Untrusted values reach the shell only through the environment.
        self.assertNotIn("compare/${{", WORKFLOW)

    def test_a_documentation_change_skips_the_lean_stages(self) -> None:
        self.assertIn('--json-out "$GITHUB_WORKSPACE/preflight-report.json"', WORKFLOW)
        self.assertIn("docs_only", WORKFLOW)
        # Every stage that builds or runs candidate code is gated on it.
        for stage in ("Build trusted validation image", "Fetch pinned dependencies", "Restricted formal validation"):
            index = WORKFLOW.index(stage)
            self.assertIn("steps.preflight.outputs.docs_only != 'true'", WORKFLOW[index:index + 900], stage)

    def test_receiver_has_restricted_formal_execution_and_report(self) -> None:
        for required in (
            "--network none",
            "--read-only",
            "--cap-drop ALL",
            "no-new-privileges",
            "--memory 4g",
            "lake exe cache get",
            "preflight-report.json",
            "report-output/report.json",
            '-v "$GITHUB_WORKSPACE/candidate:/candidate:ro"',
            '-v "$GITHUB_WORKSPACE/candidate/.lake:/candidate/.lake"',
            '-v "$GITHUB_WORKSPACE/report-output:/report-output"',
            'chmod 0777 "$GITHUB_WORKSPACE/report-output"',
        ):
            self.assertIn(required, WORKFLOW)

    def test_every_cache_fetch_builds_what_the_mathlib_cache_is_missing(self) -> None:
        for name, workflow in MATHLIB_WORKFLOWS.items():
            with self.subTest(workflow=name):
                self.assertIn(FETCH_AND_FILL, workflow)
                self.assertEqual(workflow.count("lake exe cache get"), workflow.count(FETCH_AND_FILL))

    def test_mathlib_rebuilds_have_room_for_a_slow_runner(self) -> None:
        """The v4.34.0 index and audit took 30 minutes on one runner and over 45 on another."""
        for name, minimum in (("mathlib-upgrade.yml", 90), ("test.yml", 75), ("build-mathlib-index.yml", 60)):
            with self.subTest(workflow=name):
                limits = [int(value) for value in re.findall(r"timeout-minutes: (\d+)", MATHLIB_WORKFLOWS[name])]
                self.assertGreaterEqual(max(limits), minimum)

    def test_receiver_image_installs_the_pinned_toolchain_via_its_shared_elan_volume(self) -> None:
        self.assertIn("FROM debian:bookworm-slim", DOCKERFILE)
        self.assertIn("elan-init.sh", DOCKERFILE)
        self.assertIn("--retry 5 --retry-all-errors", DOCKERFILE)
        self.assertIn("--default-toolchain none", DOCKERFILE)
        self.assertIn("/usr/local/bin/lake", DOCKERFILE)
        self.assertIn('ELAN_HOME=/elan', DOCKERFILE)
        self.assertIn('-v "$GITHUB_WORKSPACE/elan:/elan"', WORKFLOW)
        self.assertIn('-v "$GITHUB_WORKSPACE/elan:/elan:ro"', WORKFLOW)
        self.assertIn(FETCH_AND_FILL, WORKFLOW)
        self.assertIn("for attempt in 1 2 3", WORKFLOW)
        self.assertNotIn("sh -lc 'lake update", WORKFLOW)
        self.assertNotIn("leanprover/lean4", DOCKERFILE)

    def test_all_subject_modules_build_and_the_umbrella_is_trusted_post_merge_output(self) -> None:
        self.assertIn('globs = ["LeanFrontier", "LeanFrontier.+"]', LAKEFILE)
        self.assertIn("LeanFrontier/**/*.lean", SYNC_WORKFLOW)
        self.assertIn("contents: write", SYNC_WORKFLOW)
        self.assertIn("tools/generate_umbrella.py", SYNC_WORKFLOW)
        umbrella = (ROOT / "LeanFrontier.lean").read_text()
        self.assertLess(umbrella.index("import LeanFrontier"), umbrella.index("/-!"))

    def test_receiver_uses_the_active_mathlib_fingerprint_index(self) -> None:
        validator = (ROOT / "tools" / "frontier_validate.py").read_text()
        self.assertIn("load_release_policy", validator)
        self.assertIn("fingerprint_index", validator)
        self.assertIn("Mathlib fingerprint index does not match the pinned revision", validator)
        self.assertNotIn('"--all", match_arg, "Mathlib"', validator)

    def test_container_limits_match_the_policy_they_claim_to_enforce(self) -> None:
        """max_memory_bytes and max_disk_bytes bind in the workflow, not the validator."""
        limits = json.loads((ROOT / "policy" / "limits.json").read_text())
        gib = limits["max_memory_bytes"] // (1024 ** 3)
        self.assertIn(f"--memory {gib}g", WORKFLOW)
        self.assertIn(f"--tmpfs /tmp:size={limits['max_disk_bytes'] // (1024 ** 3)}g", WORKFLOW)

    def test_every_policy_key_binds_somewhere(self) -> None:
        """A policy file that advertises knobs the code ignores is not a boundary."""
        readers = "".join(
            path.read_text()
            for path in sorted((ROOT / "tools").glob("*.py"))
            + sorted((ROOT / ".github" / "workflows").glob("*.yml")))
        # Bound by container flags in validate-submission.yml rather than by
        # name: --memory and --tmpfs carry the values, not the key strings.
        enforced_by_the_workflow = {"max_memory_bytes", "max_disk_bytes"}
        for path in sorted((ROOT / "policy").glob("*.json")):
            for key in json.loads(path.read_text()):
                if key in {"policy_version", "notes", "rationale"} | enforced_by_the_workflow:
                    continue
                # Bare name, not a JSON literal: a workflow reads these with
                # jq, where the key appears as `.logins` rather than "logins".
                self.assertIn(key, readers, f"{path.name} advertises {key}, nothing reads it")

    def test_receiver_replays_submitted_modules_through_the_kernel(self) -> None:
        validator = (ROOT / "tools" / "frontier_validate.py").read_text()
        self.assertIn('"lake", "env", "leanchecker"', validator)
        self.assertIn("KERNEL_RECHECK_FAILED", validator)
        self.assertIn("DEPRECATED_API", validator)
        self.assertIn("`DEPRECATED_API`", (ROOT / "CONTRACT.md").read_text(encoding="utf-8"))
        self.assertIn("kernel_recheck_timeout_seconds", validator)

    def test_receiver_smoke_tests_downstream_imports(self) -> None:
        validator = (ROOT / "tools" / "frontier_validate.py").read_text()
        self.assertIn("def downstream_smoke", validator)
        self.assertIn('SCRATCH = Path("/tmp/leanfrontier")', validator)
        self.assertIn('report.observations["downstream_import_smoke"] = "pass"', validator)

    def test_generated_pull_requests_are_brought_forward_after_a_merge(self) -> None:
        """Auto-merge does not update branches, and the ruleset requires up to date."""
        self.assertIn("branches: [main]", RECONCILE_WORKFLOW)
        self.assertIn("gh pr update-branch", RECONCILE_WORKFLOW)
        self.assertIn('startswith("automation/generated/")', RECONCILE_WORKFLOW)
        # Only the app's own generated output, never a contributor's branch.
        self.assertIn('.author.login == "app/${{ steps.app-token.outputs.app-slug }}"', RECONCILE_WORKFLOW)
        self.assertIn("actions/create-github-app-token", RECONCILE_WORKFLOW)

    def test_generated_pull_request_staleness_is_read_from_git(self) -> None:
        """#184 and #199 read neither BEHIND nor UNKNOWN right after main moved.

        mergeStateStatus is recomputed lazily, and required checks that were
        still pending when main moved hide BEHIND behind another state. The
        commit graph answers the question directly.
        """
        self.assertIn("/compare/${base}...${sha}", RECONCILE_WORKFLOW)
        self.assertIn("--jq .behind_by", RECONCILE_WORKFLOW)
        self.assertNotIn(".mergeStateStatus", RECONCILE_WORKFLOW)
        # A generated pull request whose head was pushed after the last merge's
        # reconcile listed pull requests is caught when its checks complete.
        self.assertIn("workflow_run:", RECONCILE_WORKFLOW)
        self.assertIn("workflows: [test, validate-submission]", RECONCILE_WORKFLOW)
        self.assertIn("types: [completed]", RECONCILE_WORKFLOW)
        # workflow_run carries a write token even for fork runs: the job must
        # never check out or execute the triggering run's code.
        self.assertNotIn("actions/checkout", RECONCILE_WORKFLOW)
        self.assertNotIn("github.event.workflow_run.head", RECONCILE_WORKFLOW)

    def test_catalogue_defers_to_the_observation_writer(self) -> None:
        """Racing it can only publish a render without receiver-report links."""
        self.assertIn("Defer to the observation writer when a submission landed", CATALOGUE_WORKFLOW)
        self.assertIn("-- 'Submissions/*.json'", CATALOGUE_WORKFLOW)
        self.assertIn("skip=true", CATALOGUE_WORKFLOW)
        self.assertIn("if: steps.ownership.outputs.skip != 'true'", CATALOGUE_WORKFLOW)
        # The diff needs the predecessor commit, exactly as the observation
        # writer needs its merge parent.
        self.assertIn("fetch-depth: 2", CATALOGUE_WORKFLOW)
        # The observation writer must still regenerate it, or nothing would.
        self.assertIn("generate_catalogue.py", OBSERVATION_WORKFLOW)

    def test_rejection_aggregates_are_trusted_and_aggregate_only(self) -> None:
        """Weekly counts from run artifacts: trusted code on main, no candidate
        code, and nothing that identifies a submitter."""
        self.assertIn("schedule:", REJECTIONS_WORKFLOW)
        self.assertNotIn("pull_request", REJECTIONS_WORKFLOW.split("jobs:")[0])
        self.assertIn("actions: read", REJECTIONS_WORKFLOW)
        self.assertIn("python3 tools/collect_rejections.py --root .", REJECTIONS_WORKFLOW)
        self.assertIn("git add experiments/rejections.csv", REJECTIONS_WORKFLOW)
        collector = (ROOT / "tools" / "collect_rejections.py").read_text()
        header = collector.split('HEADER = """', 1)[1].split('"""', 1)[0]
        self.assertTrue(header.rstrip().endswith("week,code,runs"))
        for identifying in ("login", "author", "head_branch", "pull_requests"):
            self.assertNotIn(identifying, collector)

    def test_the_catalogue_writers_install_graphviz_before_drawing(self) -> None:
        """Both writers draw the import graph; without dot the step fails loudly."""
        for workflow, command in (
            (CATALOGUE_WORKFLOW, "python3 tools/generate_catalogue.py"),
            (OBSERVATION_WORKFLOW, ".trusted-receiver/tools/generate_catalogue.py --root ."),
        ):
            self.assertIn("apt-get install -y --no-install-recommends graphviz", workflow)
            self.assertLess(workflow.index("graphviz"), workflow.index(command))

    def test_catalogue_is_trusted_post_merge_output(self) -> None:
        self.assertIn("LeanFrontier/**/*.lean", CATALOGUE_WORKFLOW)
        self.assertIn("Submissions/**/*.json", CATALOGUE_WORKFLOW)
        self.assertIn("tools/generate_catalogue.py", CATALOGUE_WORKFLOW)
        self.assertIn("contents: write", CATALOGUE_WORKFLOW)
        self.assertIn("receiver-observations/**/*.json", CATALOGUE_WORKFLOW)

    def test_accepted_receiver_reports_are_persisted_only_after_merge(self) -> None:
        for required in (
            "push:",
            "branches: [main]",
            "actions: write",
            "tools/persist_observation.py",
            "receiver-artifact/report-output/report.json",
            "receiver-observations",
        ):
            self.assertIn(required, OBSERVATION_WORKFLOW)

    def test_observations_are_written_without_a_fork_trigger(self) -> None:
        """`pull_request_target` reads fork code in a trusted context; a merge to main does not."""
        self.assertNotIn("pull_request_target:", OBSERVATION_WORKFLOW)
        self.assertNotIn("allow-unsafe-pr-checkout", OBSERVATION_WORKFLOW)
        self.assertNotIn("github.event.pull_request.", OBSERVATION_WORKFLOW)
        # Revisions come from the merge commit's own parents.
        self.assertIn('base="$(git rev-parse "$merge^1")"', OBSERVATION_WORKFLOW)
        self.assertIn('head="$(git rev-parse --verify --quiet "$merge^2"', OBSERVATION_WORKFLOW)

    def test_observation_checkout_keeps_the_merge_parent_and_fails_loudly(self) -> None:
        """A shallow checkout cannot resolve `<merge>^1`, and process substitution hides it."""
        self.assertIn("fetch-depth: 2", OBSERVATION_WORKFLOW)
        self.assertIn('git rev-parse --verify --quiet "$merge^1" > /dev/null', OBSERVATION_WORKFLOW)

    def test_post_merge_writer_runs_trusted_code_on_merged_data(self) -> None:
        """`pull_request_target` carries a write token: never execute the merged tree."""
        self.assertIn("ref: ${{ steps.submission.outputs.base }}", OBSERVATION_WORKFLOW)
        self.assertIn("path: .trusted-receiver", OBSERVATION_WORKFLOW)
        self.assertIn(".trusted-receiver/tools/persist_observation.py", OBSERVATION_WORKFLOW)
        self.assertIn(".trusted-receiver/tools/generate_catalogue.py --root .", OBSERVATION_WORKFLOW)
        self.assertNotIn("python3 tools/persist_observation.py", OBSERVATION_WORKFLOW)
        self.assertNotIn("run: python3 tools/generate_catalogue.py", OBSERVATION_WORKFLOW)

    def test_post_merge_writer_refuses_a_submission_touching_trusted_paths(self) -> None:
        self.assertIn("Refuse to record if the merge touched trusted infrastructure", OBSERVATION_WORKFLOW)
        for guarded in (".github", "tools", "policy", "schema", "lakefile.toml", "lean-toolchain"):
            self.assertIn(guarded, OBSERVATION_WORKFLOW)

    def test_every_generator_may_dispatch_the_checks_it_depends_on(self) -> None:
        """Opening the protected pull request is useless without dispatching its checks."""
        for workflow in (SYNC_WORKFLOW, CATALOGUE_WORKFLOW, OBSERVATION_WORKFLOW):
            self.assertIn("actions: write", workflow)

    def test_generators_authenticate_as_the_app(self) -> None:
        """GITHUB_TOKEN pull requests never trigger the checks the ruleset requires."""
        for workflow in (SYNC_WORKFLOW, CATALOGUE_WORKFLOW, OBSERVATION_WORKFLOW, UPGRADE_WORKFLOW):
            self.assertIn("actions/create-github-app-token", workflow)
            self.assertIn("client-id: ${{ vars.APP_CLIENT_ID }}", workflow)
            self.assertIn("private-key: ${{ secrets.APP_PRIVATE_KEY }}", workflow)
            self.assertIn("token: ${{ steps.app-token.outputs.token }}", workflow)
            self.assertNotIn("GH_TOKEN: ${{ github.token }}", workflow)
            # The commit identity follows the app rather than a hardcoded bot.
            self.assertNotIn("github-actions[bot]", workflow)

    def test_trusted_generators_open_protected_maintenance_prs(self) -> None:
        for workflow in (SYNC_WORKFLOW, CATALOGUE_WORKFLOW, OBSERVATION_WORKFLOW):
            self.assertIn("automation/generated/", workflow)
            self.assertIn("gh pr create", workflow)
            self.assertIn("gh workflow run validate-submission.yml", workflow)
            self.assertIn("gh pr merge", workflow)
            self.assertNotIn("git push\n", workflow)

    def test_owner_maintenance_prs_have_a_separate_validation_path(self) -> None:
        self.assertIn("validate-maintenance:", WORKFLOW)
        self.assertIn("startsWith(github.event.pull_request.head.ref, 'maintenance/')", WORKFLOW)
        self.assertIn("github.event.pull_request.author_association == 'OWNER'", WORKFLOW)
        self.assertIn(f"github.event.pull_request.user.login == '{GENERATOR_BOT}'", WORKFLOW)

    def test_a_branch_name_alone_never_skips_the_ordinary_receiver(self) -> None:
        """Head refs are submitter-controlled: each exemption must also pin the author."""
        for required in (
            "!(startsWith(github.event.pull_request.head.ref, 'automation/generated/') &&",
            "!(startsWith(github.event.pull_request.head.ref, 'maintenance/') &&",
            "!(startsWith(github.event.pull_request.head.ref, 'dependabot/') &&\n"
            "        github.event.pull_request.user.login == 'dependabot[bot]')",
        ):
            self.assertIn(required, WORKFLOW)
        self.assertNotIn(
            "!startsWith(github.event.pull_request.head.ref, 'maintenance/')", WORKFLOW
        )
        self.assertNotIn(
            "!startsWith(github.event.pull_request.head.ref, 'automation/generated/')", WORKFLOW
        )

    def test_dependabot_is_routed_to_maintenance_and_never_bumps_checkout_past_v5(self) -> None:
        self.assertIn(
            "(startsWith(github.event.pull_request.head.ref, 'dependabot/') &&\n"
            "        github.event.pull_request.user.login == 'dependabot[bot]'))",
            WORKFLOW,
        )
        dependabot = (ROOT / ".github" / "dependabot.yml").read_text()
        self.assertIn("dependency-name: actions/checkout", dependabot)
        self.assertIn('update-types: ["version-update:semver-major"]', dependabot)

    def test_generated_output_validation_does_not_execute_candidate_code(self) -> None:
        validator = (ROOT / "tools" / "validate_generated.py").read_text()
        self.assertIn('allowed(path)', validator)
        self.assertIn('generate_umbrella.py', validator)
        self.assertIn('generate_catalogue.py', validator)
        self.assertNotIn('lake build', validator)

    def test_ordinary_receiver_never_runs_for_manual_generated_validation(self) -> None:
        self.assertIn("github.event_name == 'pull_request' &&", WORKFLOW)

    def test_pages_deployment_includes_catalogue_and_field_notes(self) -> None:
        for required in (
            "docs/website/**",
            "docs/catalogue/**",
            "mkdir -p _site/catalogue",
            "cp -R docs/website/. _site/",
            "cp -R docs/catalogue/. _site/catalogue/",
            "path: _site",
        ):
            self.assertIn(required, PAGES_WORKFLOW)

    def test_deployed_site_uses_project_root_navigation(self) -> None:
        homepage = (ROOT / "docs" / "website" / "index.html").read_text()
        notes = (ROOT / "docs" / "website" / "notes" / "field-note-01.html").read_text()
        catalogue_generator = (ROOT / "tools" / "generate_catalogue.py").read_text()
        self.assertIn('href="catalogue/"', homepage)
        self.assertNotIn('href="../catalogue/"', homepage)
        self.assertIn('href="../catalogue/"', notes)
        self.assertIn('<a href=\\"../\\">LeanFrontier</a>', catalogue_generator)

    def test_trusted_generators_are_serialized(self) -> None:
        for workflow in (SYNC_WORKFLOW, CATALOGUE_WORKFLOW):
            self.assertIn("group: trusted-generated-main", workflow)
            self.assertIn("cancel-in-progress: false", workflow)

    def test_mathlib_upgrader_uses_only_trusted_tagged_release_inputs(self) -> None:
        for required in (
            "schedule:",
            "workflow_dispatch:",
            "leanprover-community/mathlib4",
            "prerelease == false",
            "draft == false",
            "maintenance/mathlib-upgrade-",
            "--network none",
            "--read-only",
            "tools/update_mathlib_release.py",
            "tools/audit_mathlib_upgrade.py",
            "gh pr merge \"$pr\" --auto --merge",
        ):
            self.assertIn(required, UPGRADE_WORKFLOW)
        self.assertNotIn("/pulls", UPGRADE_WORKFLOW)

    def test_every_step_using_the_trusted_checkout_shares_its_guard(self) -> None:
        """A step that runs .trusted-receiver code must be skipped whenever that checkout is.

        The accumulation step was added without the guard, ran on a maintenance
        merge that skipped the checkout, and failed on a missing file.
        """
        steps = OBSERVATION_WORKFLOW.split("\n      - ")
        checkout = next(step for step in steps if step.startswith("name: Check out the trusted receiver revision"))
        guard = next(line.strip() for line in checkout.splitlines() if line.strip().startswith("if:"))
        users = [step for step in steps if ".trusted-receiver/tools/" in step]
        self.assertTrue(users)
        for step in users:
            with self.subTest(step=step.splitlines()[0]):
                self.assertIn(guard, step)

    def test_the_merge_queue_is_maintainer_triggered_and_never_overrides(self) -> None:
        """The sequencing a maintainer did by hand, made reproducible.

        Strict up-to-date checks mean each merge leaves the rest behind, so a
        burst is merged one at a time with a branch update and a full
        revalidation between. The queue automates the waiting, not the
        decision: it merges nothing that the receiver has not accepted.
        """
        queue = (ROOT / ".github" / "workflows" / "maintainer-merge-queue.yml").read_text()
        self.assertIn("workflow_dispatch:", queue)
        self.assertNotIn("schedule:", queue)
        # Only what a maintainer could do by hand, and never a bypass.
        self.assertNotIn("--admin", queue)
        self.assertNotIn("--auto", queue)
        self.assertNotIn("bypass", queue)
        self.assertIn("actions/create-github-app-token", queue)
        # Numbers arrive as untrusted input and are validated before use.
        self.assertIn("^[0-9 ]+$", queue)
        self.assertIn("PULL_REQUESTS: ${{ inputs.pull_requests }}", queue)
        self.assertNotIn("${{ inputs.pull_requests }}\n          gh", queue)
        # It stops rather than guessing when a check has actually failed.
        self.assertIn("failing check", queue)
        self.assertIn("concurrency:", queue)

    def test_the_merge_queue_stops_instead_of_waiting_blind(self) -> None:
        """On #404 the queue waited an hour on a failed check, gave up without a
        word, and then looped on 401s once its hour-long token expired.

        Under pipefail, `gh pr checks | ... | grep -q fail` takes gh's exit
        status (1 when a check failed) over grep's match, so it never matched.
        """
        queue = (ROOT / ".github" / "workflows" / "maintainer-merge-queue.yml").read_text()
        self.assertIn("set -uo pipefail", queue)
        self.assertNotRegex(queue, r"gh pr checks[^\n|]*\|(?!\|)")  # a pipe, not ||
        self.assertIn('checks="$(gh pr checks', queue)
        self.assertIn("cannot read the checks of", queue)
        # It says when it gives up, and it stops before the token expires.
        self.assertIn('if [ "$settled" != true ]', queue)
        self.assertIn("50 * 60", queue)
        self.assertIn("re-run the queue with: $remaining", queue)

    def test_the_merge_queue_reads_checks_under_bash_e(self) -> None:
        """Run the queue's check-reading block the way Actions does (bash -e,
        pipefail) against a stub gh: pending must wait, failing must stop, an
        unreadable result must stop. Reading the code let two bugs through."""
        import subprocess
        import tempfile
        queue = (ROOT / ".github" / "workflows" / "maintainer-merge-queue.yml").read_text()
        block = queue.split("# BEGIN read-checks", 1)[1].split("# END read-checks", 1)[0]
        cases = {
            "pending": ("build\tpending\t0\turl", 8, 0, "reached the end"),
            "passed": ("build\tpass\t1m\turl", 0, 0, "reached the end"),
            "failed": ("build\tfail\t1m\turl", 1, 1, "has a failing check"),
            "unreadable": ("HTTP 401: Bad credentials", 1, 1, "cannot read the checks"),
        }
        for name, (table, status, expected_exit, expected_text) in cases.items():
            with self.subTest(name), tempfile.TemporaryDirectory() as directory:
                stub = pathlib.Path(directory) / "gh"
                stub.write_text(f"#!/bin/sh\nprintf '{table}\\n'\nexit {status}\n")
                stub.chmod(0o755)
                script = "set -euo pipefail\npr=1\n" + block + "\necho reached the end\n"
                result = subprocess.run(["bash", "-e", "-c", script], capture_output=True, text=True,
                                        env={"PATH": f"{directory}:/usr/bin:/bin", "GITHUB_REPOSITORY": "o/r"})
                self.assertEqual(result.returncode, expected_exit, result.stdout + result.stderr)
                self.assertIn(expected_text, result.stdout)

    def test_the_merge_queue_names_the_workflow_permission_it_lacks(self) -> None:
        """#406 changed two workflows; updating a fork branch then meant pushing
        workflow files, which the app may not do, and the queue blamed the
        contributor's fork settings instead. The app must stay without that
        permission, so the queue has to say what a person should do."""
        queue = (ROOT / ".github" / "workflows" / "maintainer-merge-queue.yml").read_text()
        self.assertIn('grep -q "workflows. permission"', queue)
        self.assertIn("Run 'gh pr update-branch $pr' as a maintainer", queue)
        for workflow in (ROOT / ".github" / "workflows").glob("*.yml"):
            self.assertNotIn("permission-workflows", workflow.read_text(), workflow.name)

    def test_the_statement_screen_runs_offline_and_cannot_write_the_tree(self) -> None:
        """It runs Lean on statements taken from submitted source."""
        screen = (ROOT / ".github" / "workflows" / "screen-statements.yml").read_text()
        offline = screen[screen.index("State every accepted entrypoint"):]
        for flag in ("--network none", "--read-only", "--cap-drop ALL", "/workspace:ro"):
            self.assertIn(flag, offline)
        self.assertIn("tools/screen_statements.py", offline)
        self.assertIn("contents: read", screen)
        self.assertNotIn("secrets.", screen)

    def test_every_job_names_its_runner_image(self) -> None:
        """ubuntu-latest moves when GitHub decides (26.04 from 19 October 2026).
        The receiver's host should change in a reviewed pull request instead."""
        for workflow in sorted((ROOT / ".github" / "workflows").glob("*.yml")):
            for runner in re.findall(r"runs-on: (\S+)", workflow.read_text()):
                self.assertRegex(runner, r"^ubuntu-\d\d\.\d\d$", workflow.name)

    def test_a_release_candidate_never_arms_auto_merge(self) -> None:
        """The upgrade armed auto-merge on whatever it opened; an rc that passed
        its audit would have merged into main by itself."""
        upgrade = UPGRADE_WORKFLOW
        rc = upgrade.index("*-*)")
        final = upgrade.index("            *)\n", rc)
        self.assertNotIn("--auto", upgrade[rc:final])
        self.assertIn("--draft", upgrade[rc:final])
        self.assertIn("--auto", upgrade[final:upgrade.index("esac", final)])

    def test_the_upgrade_pushes_with_a_token_minted_after_the_audit(self) -> None:
        """An app token lives one hour; the v4.36.0 audit took 84 minutes, and
        the push that followed failed with "Bad credentials"."""
        upgrade = UPGRADE_WORKFLOW
        audit = upgrade.index("tools/audit_mathlib_upgrade.py")
        mint = upgrade.index("id: pr-token")
        push = upgrade.index("git push")
        self.assertLess(audit, mint)
        self.assertLess(mint, push)
        self.assertIn("GH_TOKEN: ${{ steps.pr-token.outputs.token }}", upgrade)
        self.assertNotIn("persist-credentials: true", upgrade)

    def test_no_workflow_pins_an_action_that_runs_on_node_20(self) -> None:
        """GitHub retires the Node 20 runtime; these majors still declare it."""
        node20 = {
            "actions/checkout": 4,
            "actions/create-github-app-token": 2,
            "actions/upload-artifact": 4,
            "actions/configure-pages": 5,
            "actions/deploy-pages": 4,
            "actions/upload-pages-artifact": 4,
        }
        for workflow in sorted((ROOT / ".github" / "workflows").glob("*.yml")):
            for action, major in re.findall(r"uses: ([\w./-]+)@v(\d+)", workflow.read_text()):
                if action in node20:
                    self.assertGreater(int(major), node20[action], f"{workflow.name}: {action}@v{major}")

    def test_auto_merge_cannot_be_reached_by_untrusted_code(self) -> None:
        """A fork's pull_request token has no secrets, so this must run post hoc."""
        self.assertIn("workflow_run:", AUTO_MERGE_WORKFLOW)
        self.assertIn("workflows: [validate-submission]", AUTO_MERGE_WORKFLOW)
        self.assertNotIn("pull_request:", AUTO_MERGE_WORKFLOW)
        self.assertNotIn("pull_request_target:", AUTO_MERGE_WORKFLOW)
        self.assertIn("github.event.workflow_run.conclusion == 'success'", AUTO_MERGE_WORKFLOW)
        self.assertIn("github.event.workflow_run.event == 'pull_request'", AUTO_MERGE_WORKFLOW)

    def test_auto_merge_reads_the_allowlist_from_the_trusted_branch(self) -> None:
        self.assertIn("ref: ${{ github.event.repository.default_branch }}", AUTO_MERGE_WORKFLOW)
        self.assertIn("persist-credentials: false", AUTO_MERGE_WORKFLOW)
        self.assertIn("policy/auto_merge_allowlist.json", AUTO_MERGE_WORKFLOW)
        self.assertIn("actions/create-github-app-token", AUTO_MERGE_WORKFLOW)
        self.assertNotIn("github.event.workflow_run.head_branch", AUTO_MERGE_WORKFLOW)

    def test_auto_merge_refuses_a_pull_request_that_moved_after_validation(self) -> None:
        self.assertIn('if [ "$head_now" != "$HEAD_SHA" ]', AUTO_MERGE_WORKFLOW)
        # Process substitution hides a failing gh call; an earlier writer
        # reported success while recording nothing for exactly that reason.
        self.assertNotIn("< <(", AUTO_MERGE_WORKFLOW)

    def test_auto_merge_never_lands_trusted_infrastructure_unattended(self) -> None:
        self.assertIn("maintenance/*)", AUTO_MERGE_WORKFLOW)

    def test_auto_merge_allowlist_holds_plausible_logins(self) -> None:
        allowlist = json.loads((ROOT / "policy" / "auto_merge_allowlist.json").read_text())
        self.assertIn(GENERATOR_BOT, allowlist["logins"])
        for login in allowlist["logins"]:
            self.assertRegex(login, r"^[A-Za-z\d](?:[A-Za-z\d]|-(?=[A-Za-z\d])){0,38}(?:\[bot\])?$")

    def test_observation_writer_regenerates_the_experiment_ledger(self) -> None:
        """The ledger derives from Submissions/, which this writer owns."""
        self.assertIn("generate_experiment_ledger.py", OBSERVATION_WORKFLOW)
        self.assertIn("generate_accumulation_series.py", OBSERVATION_WORKFLOW)
        self.assertIn("git fetch --quiet --unshallow origin", OBSERVATION_WORKFLOW)
        self.assertIn("experiments/launcher-ab.csv", OBSERVATION_WORKFLOW)
        # Regenerating a file is not publishing it. From #301 to this test the
        # series was rebuilt after every merge and then left out of the commit,
        # so it froze at the day it was introduced while looking maintained.
        staged = [line.strip() for line in OBSERVATION_WORKFLOW.splitlines()
                  if line.strip().startswith(("git add ", "git diff --quiet -- "))]
        self.assertEqual(len(staged), 2, staged)
        for line in staged:
            self.assertIn("experiments/launcher-ab.csv", line)
            self.assertIn("experiments/accumulation.csv", line)
        # The catalogue writer must not also claim it, or the two race.
        self.assertNotIn("generate_experiment_ledger.py", CATALOGUE_WORKFLOW)

    def test_every_rejection_code_the_receiver_emits_is_in_the_contract(self) -> None:
        """A stable code nobody documented is not a stable code."""
        validator = (ROOT / "tools" / "frontier_validate.py").read_text()
        contract = (ROOT / "CONTRACT.md").read_text()
        emitted = set(re.findall(r'report\.reject\(\s*"([A-Z_]+)"', validator))
        for code in sorted(emitted):
            self.assertIn(code, contract, f"{code} is emitted but absent from CONTRACT.md")

    def test_the_validator_and_the_schema_agree_on_the_claim_keys(self) -> None:
        """Two sources of truth for one key set is one too many.

        `launcher_arm` was added to the schema while the validator kept a
        hardcoded set, so the receiver rejected a claim the schema permits --
        and only in CI, because the client stamped the field after validating.
        """
        schema = json.loads((ROOT / "schema" / "submission.schema.json").read_text())
        validator = (ROOT / "tools" / "frontier_validate.py").read_text()
        for key in schema["properties"]:
            self.assertIn(f'"{key}"', validator,
                          f"schema advertises {key}; the validator's key set does not mention it")

    def test_generated_paths_the_writers_commit_are_all_permitted(self) -> None:
        """The writer and the gate keep separate lists; they must agree.

        The observation writer began committing experiments/launcher-ab.csv
        while validate_generated.py's allowlist did not mention it, so the
        writer's own pull request failed the gate.
        """
        import sys
        sys.path.insert(0, str(ROOT / "tools"))
        from validate_generated import allowed
        committed = set()
        for workflow in (OBSERVATION_WORKFLOW, CATALOGUE_WORKFLOW, SYNC_WORKFLOW, REJECTIONS_WORKFLOW):
            for line in workflow.splitlines():
                stripped = line.strip()
                if stripped.startswith("git add "):
                    committed |= set(stripped[len("git add "):].split())
        self.assertTrue(committed, "no generated-output commits found in the workflows")
        for path in sorted(committed):
            # A writer may stage a directory where the gate names files under
            # it, so a directory counts as permitted when its contents are.
            permitted = allowed(path) or allowed(f"{path}/any/file.json")
            self.assertTrue(permitted, f"{path} is committed by a writer but rejected by the gate")

    def test_the_newcomer_guide_names_only_real_rejection_codes(self) -> None:
        """A guide that documents a code the receiver never emits misleads the
        one reader least able to tell."""
        guide = (ROOT / "START-HERE.md").read_text()
        validator = (ROOT / "tools" / "frontier_validate.py").read_text()
        emitted = set(re.findall(r'report\.reject\(\s*"([A-Z_]+)"', validator))
        named = set(re.findall(r"`([A-Z][A-Z_]{4,})`", guide))
        self.assertTrue(named, "the guide names no rejection codes at all")
        for code in sorted(named):
            self.assertIn(code, emitted, f"START-HERE.md names {code}; the receiver never emits it")

    def test_the_newcomer_guide_points_at_the_agent_prompt_and_the_gate(self) -> None:
        guide = (ROOT / "START-HERE.md").read_text()
        self.assertIn("prompts/TRY-LEANFRONTIER.md", guide)
        self.assertIn("prompts/TRY-LEANFRONTIER-EXTEND.md", guide)
        self.assertIn("./tools/validate-submission", guide)
        self.assertIn("PREREGISTRATION.md", guide)
        self.assertIn("START-HERE.md", (ROOT / "README.md").read_text())

    def test_the_readme_covers_what_the_receiver_now_does(self) -> None:
        """A README that lags the boundary sends readers to the wrong rules."""
        readme = (ROOT / "README.md").read_text()
        for subject in ("conjecture", "auto_merge_allowlist.json",
                        "PREREGISTRATION.md", "launcher_arm", "START-HERE.md"):
            self.assertIn(subject, readme, f"README does not mention {subject}")

    def test_the_threat_model_names_every_check_it_claims(self) -> None:
        """Each guarantee in the threat model has to exist in the receiver."""
        threat = (ROOT / "docs" / "threat-model.md").read_text(encoding="utf-8")
        validator = (ROOT / "tools" / "frontier_validate.py").read_text(encoding="utf-8")
        self.assertIn("docs/threat-model.md", (ROOT / "README.md").read_text(encoding="utf-8"))
        for claim in ("leanchecker", "CORPUS_REGRESSION", "DEPRECATED_API", "BRANCH_BEHIND", "initialize", "run_cmd", "implemented_by"):
            with self.subTest(claim=claim):
                self.assertIn(claim, threat)
                self.assertIn(claim, validator)
        # The sandbox flags it advertises are the ones the workflow passes.
        for flag in ("--network none", "--read-only", "--cap-drop ALL", "--memory 4g", "--pids-limit 512"):
            with self.subTest(flag=flag):
                self.assertIn(flag, threat)
                self.assertIn(flag, WORKFLOW)

    def test_the_home_page_points_at_evidence_that_cannot_go_stale(self) -> None:
        """It said "ten subject areas" and teased Field Note 05 a month after both
        were out of date. Link the living sources; do not restate their numbers."""
        home = (ROOT / "docs" / "website" / "index.html").read_text()
        self.assertNotRegex(home, r'href="notes/field-note-\d+\.html"')
        self.assertNotIn("subject areas", home)
        for target in ('href="notes/"', 'href="catalogue/"', "experiments/accumulation.csv",
                       "PREREGISTRATION.md", "docs/threat-model.md"):
            self.assertIn(target, home)

    def test_the_latest_field_note_is_listed_and_shipped(self) -> None:
        notes = sorted((ROOT / "docs" / "website" / "notes").glob("field-note-*.html"))
        self.assertTrue(notes)
        index = (ROOT / "docs" / "website" / "notes" / "index.html").read_text()
        for note in notes:
            self.assertIn(note.name, index, f"{note.name} is not linked from the notes index")

    def test_an_upgrade_head_is_re_audited_once(self) -> None:
        """A branch push and its pull_request event each ran the 40-minute re-audit.

        Both report the required check name, so the slower copy decided the
        result. Branch pushes other than main no longer trigger the workflow,
        and a newer head cancels the older run of the same pull request.
        """
        test_workflow = MATHLIB_WORKFLOWS["test.yml"]
        self.assertIn("  push:\n    branches: [main]\n", test_workflow)
        self.assertIn("group: ${{ github.workflow }}-${{ github.event.pull_request.number || github.ref }}", test_workflow)
        self.assertIn("cancel-in-progress: ${{ github.event_name == 'pull_request' }}", test_workflow)

    def test_mathlib_upgrade_has_a_required_gate_and_a_trusted_path_policy(self) -> None:
        test_workflow = (ROOT / ".github" / "workflows" / "test.yml").read_text()
        validator = (ROOT / "tools" / "validate_mathlib_upgrade.py").read_text()
        self.assertIn("mathlib-upgrade:", test_workflow)
        self.assertIn("maintenance/mathlib-upgrade-", test_workflow)
        # The pull request's author, not whoever last pushed or re-ran it. A
        # maintainer updating the branch must re-run the audit, not skip it.
        self.assertIn('AUTHOR: ${{ github.event.pull_request.user.login || github.actor }}', test_workflow)
        self.assertIn(f'"$AUTHOR" == "{GENERATOR_BOT}"', test_workflow)
        self.assertNotIn("ACTOR: ${{ github.actor }}", test_workflow)
        self.assertIn("validate_mathlib_upgrade.py", WORKFLOW)
        self.assertIn("Mathlib upgrade changes forbidden paths", validator)
        self.assertIn("re-dispatch mathlib-release-upgrade", validator)


if __name__ == "__main__":
    unittest.main()
