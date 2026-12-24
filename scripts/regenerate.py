#!/usr/bin/env python3
"""Regenerate and byte-check all external witnesses in a new directory."""
from pathlib import Path
import sys
import subprocess
import argparse
import time
import hashlib

ROOT = Path(__file__).resolve().parents[1]


def run(out, tool, *args):
    print("Generating", out.name, tool, *map(str, args), flush=True)
    with (out / "generate.log").open("ab") as log:
        subprocess.run([sys.executable, "-B", "scripts/" + tool + ".py", *args],
                       cwd=ROOT, stdout=log, check=True)


def compare(out, stem):
    files = sorted((out / "J1J2").iterdir())
    ledger = "".join(f"{hashlib.sha256(p.read_bytes()).hexdigest()}  J1J2/{p.name}\n"
                     for p in files)
    if not files or ledger != (ROOT / "docs" / "manifests" / (stem + ".sha256")).read_text():
        raise ValueError("Unexpected files or SHA256 in " + stem)
    (out / "sheets.sha256").write_text(ledger)
    print(stem, len(files), "witnesses", hashlib.sha256(ledger.encode()).hexdigest(), flush=True)
    return len(files)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("base", type=Path)
    parser.add_argument("--jobs", type=int, default=1)
    variants = parser.add_mutually_exclusive_group()
    variants.add_argument("--ribbon", action="store_true", help="Regenerate only the 42-file subset needed for the 15-target ribbon assembly")
    variants.add_argument("--public", action="store_true", help="Regenerate only the 304-file subset needed for the 21-target public assembly")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("invalid process limit")
    out = args.base.resolve()
    out.mkdir()
    start = time.monotonic()
    import numpy
    print(sys.version, "numpy", numpy.__version__, flush=True)
    if args.ribbon:
        d = out / "wing"
        d.mkdir()
        run(d, "wing", d / "J1J2")
        count = compare(d, d.name)
        for f in (d / "J1J2").iterdir():
            if f.read_bytes() != (ROOT / "J1J2" / f.name).read_bytes():
                raise ValueError(f)
    else:
        d = out / "panels"
        d.mkdir()
        run(d, "crown", d / "J1J2")
        count = compare(d, d.name)
    d = out / "streams"
    d.mkdir()
    for name in (("XY",) if args.ribbon else ("XY", "Low", "Half", "High")):
        run(d, "seam", f"scripts/strip-seeds/{name}.json", d / "J1J2")
    count += compare(d, "stream-xy" if args.ribbon else d.name)
    for name in (("Tip",) if args.ribbon else ("Tip", "Join")):
        d = out / ("oval-" + name.lower())
        d.mkdir()
        run(d, "diamond", d / "J1J2", f"scripts/diamond-seeds/{name}.json")
        count += compare(d, d.name)
    if not args.public and not args.ribbon:
        run(out, "vertices", out / "vertices", "--jobs", str(args.jobs))
        print((out / "generate.log").read_text(), end="")
        count += sum(len(p.read_text().splitlines())
                     for p in (out / "vertices").glob("*/sheets.sha256"))
    print("Validated", count, "raw files in", round(time.monotonic()-start, 2), "seconds")


if __name__ == "__main__":
    main()
