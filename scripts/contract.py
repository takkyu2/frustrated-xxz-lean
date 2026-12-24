#!/usr/bin/env python3
"""Run local metadata and configuration checks against a pinned PalomarSubmission checkout without submitting."""
from pathlib import Path
import hashlib
import subprocess
import json
import sys
import os

POLICY = "da3848c7ad9afbcc0b500209447885d2578bd38a"
LICENSE = "cfc7749b96f63bd31c3c42b5c471bf756814053e847c10f3eb003417bc523d30"
if len(sys.argv) < 3:
    raise SystemExit("usage: contract.py PALOMAR_SUBMISSION PROJECT [PROJECT ...]")
policy = Path(sys.argv[1]).resolve(strict=True)
rev = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=policy, text=True).strip()
if rev != POLICY:
    raise SystemExit("Unexpected PalomarSubmission revision " + rev)
if subprocess.check_output(["git", "status", "--porcelain", "--untracked-files=all",
                            "--", "scripts", "taxonomies", "*.json"], cwd=policy):
    raise SystemExit("Modified policy or verifier files")
sys.path.insert(0, str(policy))
from scripts.submission_contract import load_formalization_metadata
from scripts.verify_submission import load_comparator_config, repository_license_file


def digest(p):
    with p.open("rb") as file:
        return hashlib.file_digest(file, "sha256").hexdigest()


def require(ok, message):
    if not ok:
        raise SystemExit(message)


print("Local metadata and configuration only. Policy revision", rev)
for filename in ("toolchains", "execution-profiles", "checker-revisions", "verso-toolchains"):
    path = policy / (filename + ".json")
    print(path.name, digest(path))
for path in map(Path, sys.argv[2:]):
    cfg = load_comparator_config(path / "comparator.json")
    meta = load_formalization_metadata(path / "formalization.yaml")
    names = cfg["theorem_names"]
    require(names == meta["alignment"]["targets"], "Alignment mismatch")
    require(names == [m["declaration"] for m in meta["status"]["main_results"]], "Results mismatch")
    require("external_kernels" not in cfg, "External kernels in submission config")
    require(meta["project"]["license"] == "Apache-2.0" and
            digest(repository_license_file(path)) == LICENSE, "Unexpected license")
    tc = (path / "lean-toolchain").read_text().strip()
    require(tc == "leanprover/lean4:v4.36.0", "Unexpected toolchain")
    checker = json.loads((policy / "checker-revisions.json").read_text())["checkers"][tc]
    binary = Path(os.environ["CON_RON"]).resolve(strict=True)
    require(digest(binary) == checker["binary_sha256"]["con-ron"], "Unrecognized checker")
    print("Checker", tc, checker["release_tag"], checker["release_commit"], binary, digest(binary))
    print("Passed", path, "targets", len(names), "metadata", digest(path / "formalization.yaml"),
          "config", digest(path / "comparator.json"), "license", LICENSE)
