#!/usr/bin/env python3
"""Prepare an upstream reference source tree from a square-xxz-lean checkout.

The large builds (plane, isotropic, direction, transition, and complete) reuse
pinned modules from the companion repository takkyu2/square-xxz-lean together
with the generated certificate archive square_xxz_generated_d09fa2c7a.tar.zst
(Zenodo: https://doi.org/10.5281/zenodo.25539691).

Usage:
  python3 -B scripts/prepare_reference.py TARGET SQUARE_XXZ_ROOT DEST

where TARGET is one of: plane, isotropic, direction.
SQUARE_XXZ_ROOT must be a takkyu2/square-xxz-lean checkout into which
square_xxz_generated_d09fa2c7a.tar.zst has been unpacked (for TARGET=plane,
only XXZ/Prices.lean from that archive is required).
"""
import argparse
import hashlib
from pathlib import Path
import re
import shutil

ROOT = Path(__file__).resolve().parents[1]

CLOSURE_ROOTS = {
    "isotropic": ["XXZ.CuspOrbit", "XXZ.AtlasEnergy", "XXZ.Atlas.Credit"],
    "direction": ["XXZ.Surf.Chain", "XXZ.ColorThermo", "XXZ.CuspOrbit"],
}


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def prepare_plane(square_root: Path, dest: Path) -> None:
    manifest = ROOT / "docs" / "manifests" / "plane-reference.sha256"
    entries = []
    for line in manifest.read_text().splitlines():
        digest, rel = line.split()
        entries.append((digest, Path(rel)))
    dest.mkdir(parents=True)
    for digest, rel in entries:
        src = square_root / rel
        if not src.is_file() or src.is_symlink():
            raise FileNotFoundError(
                f"Missing required upstream file {src}. "
                "Ensure square_xxz_generated_d09fa2c7a.tar.zst is unpacked into SQUARE_XXZ_ROOT."
            )
        data = src.read_bytes()
        got = sha256_bytes(data)
        if got != digest:
            raise ValueError(f"SHA-256 mismatch for {rel}: expected {digest}, got {got}")
        out = dest / rel
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_bytes(data)
    print(f"Prepared plane reference: {len(entries)} files verified against {manifest.name}")


def prepare_closure(target: str, square_root: Path, dest: Path) -> None:
    files = {}
    missing = set()

    def visit(name: str) -> None:
        if name in files or name in missing:
            return
        rel = Path(*name.split(".")).with_suffix(".lean")
        src = square_root / rel
        if not src.is_file() or src.is_symlink():
            missing.add(name)
            return
        data = src.read_bytes()
        if name == "XXZ.StripTurn":
            data = data.replace(b"public import XXZ.StripSecant\n", b"")
        elif name == "XXZ.StripRotate":
            data = data.replace(
                b"public import XXZ.StripTurn\n",
                b"public import XXZ.StripTurn\npublic import XXZ.TorSelect\n",
            )
        elif name == "XXZ.StripEnvelope":
            data = data.replace(
                b"public import XXZ.StripRotate\n",
                b"public import XXZ.StripRotate\npublic import XXZ.StripSecant\n",
            )
        elif name == "XXZ.AtlasEnergy":
            data = data.replace(
                b"public import XXZ.StripSecant\n",
                b"public import XXZ.SheetData.PlaneLower\n",
            )
        files[name] = (rel, data)
        for imp in re.findall(rb"^(?:public )?import ((?:XY|XXZ)\.[A-Za-z0-9_.]+)", data, re.M):
            visit(imp.decode())

    for root_mod in CLOSURE_ROOTS[target]:
        visit(root_mod)

    if missing:
        sample = ", ".join(sorted(missing)[:10])
        raise FileNotFoundError(
            f"Incomplete upstream closure for {target}: {len(missing)} missing module(s) "
            f"(e.g., {sample}). Unpack square_xxz_generated_d09fa2c7a.tar.zst into {square_root}."
        )

    dest.mkdir(parents=True)
    digest = hashlib.sha256()
    total_bytes = 0
    for _, (rel, data) in sorted(files.items()):
        out = dest / rel
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_bytes(data)
        digest.update(str(rel).encode() + b"\x00" + data + b"\x00")
        total_bytes += len(data)
    print(
        f"Prepared {target} reference: {len(files)} files, {total_bytes} bytes, "
        f"closure SHA-256 {digest.hexdigest()}"
    )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("target", choices=("plane", "isotropic", "direction"))
    parser.add_argument("square_xxz_root", type=Path)
    parser.add_argument("dest", type=Path)
    args = parser.parse_args()

    square_root = args.square_xxz_root.resolve()
    dest = args.dest.resolve()
    if not square_root.is_dir():
        raise SystemExit(f"Upstream repository not found: {square_root}")
    if dest.exists():
        raise SystemExit(f"Destination already exists: {dest}")

    if args.target == "plane":
        prepare_plane(square_root, dest)
    else:
        prepare_closure(args.target, square_root, dest)


if __name__ == "__main__":
    main()
