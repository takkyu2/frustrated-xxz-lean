#!/usr/bin/env python3
"""Trace every seeded build artifact copied by verify_batch.py back to its original compilation.

Run after a completed build alongside inspect_build.py (which validates the
destination objects). Ancestor build directories may be partial; only compiled
modules reused by the target build are counted, and no path outside the audit
directory is read from a seed record.
"""
import argparse
import collections
import functools
import hashlib
import json
import re
from pathlib import Path

p = argparse.ArgumentParser()
p.add_argument("source", type=Path)
p.add_argument("build", type=Path)
args = p.parse_args()
source, build = args.source.resolve(), args.build.resolve()
stem = build.parent
suffixes = (".olean", ".olean.private", ".olean.server", ".ir", ".ir.sig")


def require(ok, what):
    if not ok:
        raise SystemExit(f"Inconsistent build record: {what}")


def sha(path):
    with path.open("rb") as fh:
        return hashlib.file_digest(fh, "sha256").hexdigest()


def relative(name):
    require(re.fullmatch(r"[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*", name), name)
    return Path(*name.split(".")).with_suffix(".lean")


target = json.loads((build / "inputs.json").read_text())
for path in ("lean-toolchain", "lakefile.toml", "lake-manifest.json"):
    require(sha(source / path) == target["pins"][path], path)
print("Compiler", target["toolchain"])
print("Inventory", sha(source / "inventory.sha256"))
print("Fingerprint and journal hashes of each contributing build")


@functools.cache
def history(root):
    require(root.is_absolute() and root.parent == stem and root.resolve() == root, root)
    manifest = root / "inputs.json"
    journal = root / "completed.jsonl"
    data = json.loads(manifest.read_text())
    for key in ("toolchain", "pins"):
        require(data[key] == target[key], (root, key))
    rows = {}
    with journal.open() as records:
        for pos, entry in enumerate(records):
            row = json.loads(entry)
            n = row["name"]
            require(n in data["sources"] and n not in rows, (root, n))
            rows[n] = pos, row
    print(root.name, sha(manifest), sha(journal))
    return data["sources"], rows


sources, completed = history(build)
require(sources.keys() == completed.keys(), "incomplete target")
counts = collections.defaultdict(list)
links = collections.Counter()
chain_sha = hashlib.sha256()
artifacts = legacy = 0
for name in sorted(sources):
    rel = relative(name)
    data = (source / rel).read_bytes()
    require(hashlib.sha256(data).hexdigest() == sources[name], rel)
    parents = set(re.findall(rb"^(?:(?:public|meta) )*import ([A-Za-z0-9_.]+)", data, re.M))
    parents = {x.decode() for x in parents if not x.startswith((b"Mathlib", b"Lean", b"Lake"))}
    final = completed[name][1]
    require(final["artifacts"][".olean"] == final["olean"], name)
    root = build
    path = []
    while True:
        require(root not in path, ("cyclic seed", name))
        path.append(root)
        digest, rows = history(root)
        require(digest[name] == sources[name], (root, name, "source"))
        pos, row = rows[name]
        for key in ("time", "olean"):
            require(row[key] == final[key], (root, name, key))
        if "artifacts" in row:
            require(row["artifacts"] == final["artifacts"], (root, name, "objects"))
        else:
            require("seed" not in row, (root, name, "missing hashes"))
            legacy += 1
        for dep in parents:
            earlier, prior = rows[dep]
            require(earlier < pos, (root, name, "import order", dep))
            if "seed" in row:
                require(prior.get("seed") == row["seed"], (root, name, "mixed import", dep))
        if "seed" not in row:
            break
        prev = Path(row["seed"])
        links[root.name, prev.name] += 1
        root = prev

    # Recompute every original object, including the companion files whose
    # hashes were first recorded during the initial copy of older closures.
    base = root / "lib" / rel
    objects = {s: sha(base.with_suffix(s)) for s in suffixes if base.with_suffix(s).is_file()}
    require(objects == final["artifacts"], (root, name, "first compilation"))
    artifacts += len(objects)
    times = row["time"].split()
    require(len(times) == 5 and times[4] == "0", (root, name, "exit"))
    counts[root.name].append((float(times[1]) + float(times[2]), int(times[3]), name))
    record = [name, sources[name], sorted(parents), [x.name for x in path], objects]
    chain_sha.update((json.dumps(record, sort_keys=True, separators=(",", ":")) + "\n").encode())

for (here, previous), value in sorted(links.items()):
    print("Copies", here, "<-", previous, value)
for group, values in sorted(counts.items()):
    peak, module = max((rss, n) for _, rss, n in values)
    print("Compiled", group, "modules", len(values), "CPU s", round(sum(x[0] for x in values), 2),
          "largest process RSS KiB", peak, module)
print("Verified", len(completed), "modules", artifacts, "original artifacts",
      sum(links.values()), "copies", legacy, "original modules with olean-only journals")
print("SHA256 of sorted source, import, seed and original object records", chain_sha.hexdigest())
