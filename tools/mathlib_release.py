#!/usr/bin/env python3
"""Read and update LeanFrontier's active, tagged Mathlib release policy."""

from __future__ import annotations

import json
import re
from pathlib import Path
from typing import Any


ROOT = Path(__file__).resolve().parents[1]
DEFAULT_POLICY = ROOT / "policy" / "mathlib-release.json"
NOW_IN_MATHLIB = Path("policy") / "now-in-mathlib.json"
REQUIRED_KEYS = {"policy_version", "source_release_tag", "lean_toolchain", "mathlib_revision", "fingerprint_index"}
REVISION_RE = re.compile(r"^v\d+\.\d+\.\d+(?:-[0-9A-Za-z.]+)?$")
TOOLCHAIN_RE = re.compile(r"^leanprover/lean4:v\d+\.\d+\.\d+(?:-[0-9A-Za-z.]+)?$")
LEAN_NAME_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*$")
INDEX_RE = re.compile(r"^mathlib-fingerprints-v\d+\.\d+\.\d+(?:-[0-9A-Za-z.]+)?\.json$")


class ReleasePolicyError(ValueError):
    """The active release policy is malformed or inconsistent."""


def load_release_policy(path: Path = DEFAULT_POLICY) -> dict[str, str]:
    try:
        value: Any = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as error:
        raise ReleasePolicyError(f"cannot read Mathlib release policy: {error}") from error
    if not isinstance(value, dict) or set(value) != REQUIRED_KEYS:
        raise ReleasePolicyError("Mathlib release policy keys are invalid")
    if value.get("policy_version") != "0.1":
        raise ReleasePolicyError("Mathlib release policy version is unsupported")
    fields = ("source_release_tag", "mathlib_revision", "lean_toolchain", "fingerprint_index")
    if any(not isinstance(value.get(field), str) for field in fields):
        raise ReleasePolicyError("Mathlib release policy values must be strings")
    if value["source_release_tag"] != value["mathlib_revision"] or not REVISION_RE.fullmatch(value["mathlib_revision"]):
        raise ReleasePolicyError("Mathlib release policy must use one official tagged revision")
    if not TOOLCHAIN_RE.fullmatch(value["lean_toolchain"]):
        raise ReleasePolicyError("Mathlib release policy has an invalid Lean toolchain")
    expected = f"mathlib-fingerprints-{value['mathlib_revision']}.json"
    if value["fingerprint_index"] != expected or not INDEX_RE.fullmatch(value["fingerprint_index"]):
        raise ReleasePolicyError("Mathlib release policy has an inconsistent fingerprint index name")
    return {key: value[key] for key in REQUIRED_KEYS}


def load_now_in_mathlib(root: Path) -> list[dict[str, Any]]:
    """Accepted theorems that a later Mathlib release also contains.

    A maintainer adds an entry after an upgrade stops on MATHLIB_UPSTREAM_COLLISION
    (CONTRACT.md section 6). It changes nothing about the theorem, and it does not
    affect admission: a new submission is still compared with Mathlib itself.
    """
    path = root / NOW_IN_MATHLIB
    if not path.exists():
        return []
    try:
        value: Any = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as error:
        raise ReleasePolicyError(f"cannot read {NOW_IN_MATHLIB}: {error}") from error
    theorems = value.get("theorems") if isinstance(value, dict) and value.get("policy_version") == "0.1" else None
    if not isinstance(theorems, list):
        raise ReleasePolicyError(f"{NOW_IN_MATHLIB} is malformed")
    for item in theorems:
        names = [item.get(key) for key in ("entrypoint", "mathlib_name")] if isinstance(item, dict) else [None]
        # The names are written into a Lean file by the upgrade audit.
        if any(not isinstance(name, str) or not LEAN_NAME_RE.fullmatch(name) for name in names):
            raise ReleasePolicyError(f"{NOW_IN_MATHLIB} has an entry without valid Lean names")
        if not isinstance(item.get("submission_id"), str) or not isinstance(item.get("mathlib_pull_request"), int) \
                or not REVISION_RE.fullmatch(str(item.get("first_release"))):
            raise ReleasePolicyError(f"{NOW_IN_MATHLIB} has an incomplete entry for {names[0]}")
    if len({item["entrypoint"] for item in theorems}) != len(theorems):
        raise ReleasePolicyError(f"{NOW_IN_MATHLIB} lists an entrypoint twice")
    return theorems


def write_release_policy(path: Path, *, mathlib_revision: str, lean_toolchain: str) -> dict[str, str]:
    policy = {
        "policy_version": "0.1",
        "source_release_tag": mathlib_revision,
        "lean_toolchain": lean_toolchain,
        "mathlib_revision": mathlib_revision,
        "fingerprint_index": f"mathlib-fingerprints-{mathlib_revision}.json",
    }
    # Validate before writing so the maintenance updater cannot create a partial policy.
    temporary = path.with_suffix(".tmp")
    temporary.write_text(json.dumps(policy, indent=2, sort_keys=True) + "\n", encoding="utf-8")
    try:
        load_release_policy(temporary)
        temporary.replace(path)
    finally:
        if temporary.exists():
            temporary.unlink()
    return policy
