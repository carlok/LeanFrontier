#!/usr/bin/env python3
"""Audit the accepted corpus against the active Mathlib fingerprint index."""

from __future__ import annotations

import argparse
import hashlib
import json
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Any

from frontier_validate import deprecations, failure_output, kernel_recheck_command, lean_errors, replay_from_export, replays_from_export, run as run_bounded, silent_failure
from mathlib_release import ROOT, load_now_in_mathlib, load_release_policy


def accepted_entrypoints(root: Path) -> dict[str, str]:
    result: dict[str, str] = {}
    for path in sorted((root / "Submissions").glob("*.json")):
        record = json.loads(path.read_text(encoding="utf-8"))
        for entrypoint in record.get("entrypoints", []):
            if isinstance(entrypoint, str):
                result[entrypoint] = path.stem
    return result


def load_index(root: Path, release: dict[str, str]) -> dict[str, set[str]]:
    index = json.loads((root / "policy" / release["fingerprint_index"]).read_text(encoding="utf-8"))
    if index.get("format_version") != 1 or index.get("mathlib_revision") != release["mathlib_revision"]:
        raise ValueError("Mathlib fingerprint index does not match the active release policy")
    entries = index.get("fingerprints_by_type_hint")
    if not isinstance(entries, dict):
        raise ValueError("Mathlib fingerprint index has invalid entries")
    return {hint: set(values) for hint, values in entries.items() if isinstance(hint, str) and isinstance(values, list) and all(isinstance(value, str) for value in values)}


def resolved_mathlib_commit(root: Path) -> str:
    manifest = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))
    for package in manifest.get("packages", []):
        if isinstance(package, dict) and package.get("name") == "mathlib" and isinstance(package.get("rev"), str):
            return package["rev"]
    raise ValueError("lake-manifest.json does not contain a resolved Mathlib commit")


def fingerprint(item: dict[str, Any]) -> str | None:
    canonical = item.get("type_canonical")
    return hashlib.sha256(canonical.encode("utf-8")).hexdigest() if isinstance(canonical, str) else None


def find_collisions(entrypoints: dict[str, str], findings: dict[str, dict[str, Any]], index: dict[str, set[str]]) -> list[dict[str, str]]:
    collisions: list[dict[str, str]] = []
    for name, submission_id in sorted(entrypoints.items()):
        finding = findings.get(name)
        if finding is None:
            raise ValueError(f"accepted entrypoint is absent from the Lean audit: {name}")
        digest = fingerprint(finding)
        hint = finding.get("type_hint")
        if not isinstance(hint, str) or digest is None:
            raise ValueError(f"Lean audit emitted invalid fingerprint data for {name}")
        if digest in index.get(hint, set()):
            collisions.append({"submission_id": submission_id, "entrypoint": name, "statement_sha256": digest})
    return collisions


def split_recorded(collisions: list[dict[str, str]], known: list[dict[str, Any]]) -> tuple[list[dict[str, str]], list[dict[str, str]]]:
    """(recorded, undecided): the collisions a maintainer has recorded in
    policy/now-in-mathlib.json, with Mathlib's name for each, and the rest,
    which still stop the upgrade."""
    names = {(item["entrypoint"], item["submission_id"]): item["mathlib_name"] for item in known}
    recorded, undecided = [], []
    for item in collisions:
        name = names.get((item["entrypoint"], item["submission_id"]))
        if name is None:
            undecided.append(item)
        else:
            recorded.append({**item, "mathlib_name": name})
    return recorded, undecided


def same_statement_client(recorded: list[dict[str, str]]) -> str:
    """Lean that compiles only if each named Mathlib theorem proves ours."""
    return "import LeanFrontier\nimport Mathlib\n\n" + "".join(
        f"example : type_of% @{item['entrypoint']} := @{item['mathlib_name']}\n" for item in recorded)


def run(command: list[str], *, cwd: Path, timeout: int) -> subprocess.CompletedProcess[str]:
    return run_bounded(command, cwd, timeout)


def corpus_modules(root: Path) -> list[str]:
    """Every subject module, as Lean module names."""
    return sorted(
        path.relative_to(root).with_suffix("").as_posix().replace("/", ".")
        for path in (root / "LeanFrontier").rglob("*.lean")
    )


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    parser.add_argument("--report", type=Path, required=True)
    args = parser.parse_args(argv)
    root = args.root.resolve()
    release = load_release_policy(root / "policy" / "mathlib-release.json")
    result: dict[str, Any] = {
        "format_version": 1,
        "source_release_tag": release["source_release_tag"],
        "lean_toolchain": release["lean_toolchain"],
        "mathlib_revision": release["mathlib_revision"],
        "accepted": False,
        "code": "BUILD_FAILED",
        "kernel_recheck": "not reached",
        "collisions": [],
    }
    try:
        entrypoints = accepted_entrypoints(root)
        # After an upgrade every corpus module rebuilds, and the corpus grows.
        # Eight minutes fit 33 modules; at 95, on two runner cores, it was
        # the prime suspect when the v4.34.1 audit failed without a word.
        build = run(["lake", "build"], cwd=root, timeout=1800)
        if build.returncode:
            raise RuntimeError(lean_errors(build, None) or "lake build failed")
        # Reported, not blocking: a release that deprecates something the corpus
        # uses should still land, and the list is the follow-up maintenance work.
        # Sorted because Lake's parallel build order is not deterministic, and
        # the re-audit compares this report byte for byte.
        corpus_files = {f"{module.replace('.', '/')}.lean" for module in corpus_modules(root)}
        deprecated = sorted(deprecations(build, corpus_files))
        modules = corpus_modules(root)
        if replays_from_export(root):
            allowed = json.loads((root / "policy" / "axioms.json").read_text(encoding="utf-8"))["allowed_axioms"]
            if problem := replay_from_export(root, modules, 1800, set(allowed)):
                raise RuntimeError(problem[1])
        else:
            for module in modules:
                command = kernel_recheck_command(module, modules)
                recheck = run(command, cwd=root, timeout=900 if "--fresh" in command else 300)
                if recheck.returncode:
                    raise RuntimeError(failure_output(recheck) or silent_failure("leanchecker", module, recheck.returncode))
        audit = run(["lake", "exe", "frontier-audit", "--", "LeanFrontier"], cwd=root, timeout=240)
        if audit.returncode:
            raise RuntimeError(failure_output(audit) or "frontier-audit failed")
        findings = {item["name"]: item for line in audit.stdout.splitlines() if isinstance(item := json.loads(line), dict) and isinstance(item.get("name"), str)}
        index_path = root / "policy" / release["fingerprint_index"]
        recorded, collisions = split_recorded(
            find_collisions(entrypoints, findings, load_index(root, release)), load_now_in_mathlib(root))
        with tempfile.TemporaryDirectory(prefix="leanfrontier-upgrade-client-") as directory:
            client = Path(directory) / "Client.lean"
            client.write_text("import LeanFrontier\n\n" + "\n".join(f"#check {name}" for name in sorted(entrypoints)) + "\n", encoding="utf-8")
            smoke = run(["lake", "env", "lean", str(client)], cwd=root, timeout=120)
            if smoke.returncode:
                raise RuntimeError(lean_errors(smoke, None) or "downstream entrypoint smoke test failed")
            if recorded:
                client.write_text(same_statement_client(recorded), encoding="utf-8")
                same = run(["lake", "env", "lean", str(client)], cwd=root, timeout=300)
                if same.returncode:
                    raise RuntimeError("policy/now-in-mathlib.json names a Mathlib theorem that does not prove ours: "
                                       + (lean_errors(same, None) or "the comparison did not compile"))
        result.update({
            "mathlib_commit": resolved_mathlib_commit(root),
            "fingerprint_index": release["fingerprint_index"],
            "fingerprint_index_sha256": hashlib.sha256(index_path.read_bytes()).hexdigest(),
            "entrypoint_count": len(entrypoints),
            "downstream_import_smoke": "pass",
            "kernel_recheck": "pass",
            "corpus_deprecations": deprecated,
            "collisions": collisions,
            "now_in_mathlib": recorded,
            "accepted": not collisions,
            "code": "MATHLIB_UPSTREAM_COLLISION" if collisions else "ACCEPTED",
        })
    except (OSError, ValueError, KeyError, json.JSONDecodeError, RuntimeError, subprocess.TimeoutExpired) as error:
        result["error"] = str(error)
    args.report.parent.mkdir(parents=True, exist_ok=True)
    args.report.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    if not result["accepted"]:
        # The report can be lost with the container that wrote it; the verdict
        # must also reach the log. The v4.34.1 upgrade failed after fifty
        # minutes with nothing but "exit code 1" to show for it.
        detail = result.get("error") or f"{len(result['collisions'])} collision(s) with Mathlib"
        print(f"upgrade audit rejected {result['mathlib_revision']}: {result['code']}: {detail}", file=sys.stderr)
    return 0 if result["accepted"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
