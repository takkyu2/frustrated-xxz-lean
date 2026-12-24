#!/usr/bin/env python3
"""Compare an isolated Lake build against an independent con-ron export replay.

Run from the root of an assembled project while storing raw exports outside the
checkout. The committed comparator.json remains unchanged, and the exact same
Solution export bytes are checked by both Lean and con-ron with SHA-256 digests
verified before and after each checker. This helper is for local verification
only and is not an official registry preflight.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess as sp
import time

parser = argparse.ArgumentParser()
parser.add_argument("dest", type=Path)
parser.add_argument("--only-export", action="store_true")
parser.add_argument("--existing", choices=["lean", "con-ron"])
args = parser.parse_args()
if args.existing and args.only_export:
    parser.error("Cannot combine --only-export with --existing")
root = Path.cwd().resolve()
dest = args.dest.resolve()
if dest.is_relative_to(root):
    raise ValueError("Store raw exports outside the assembled project directory")
if not args.existing:
    dest.mkdir()
cg = None
if Path("/proc/self/cgroup").is_file():
    cand = Path("/sys/fs/cgroup") / Path("/proc/self/cgroup").read_text().strip().split("::")[-1].lstrip("/")
    if cand.is_dir():
        cg = cand
def cg_read(name):
    return (cg / name).read_text().strip() if (cg and (cg / name).is_file()) else "n/a"
os.environ.update(LEAN_NUM_THREADS="1", LEAN_IMPORT_WORKERS="1", OMP_NUM_THREADS="1",
                  OPENBLAS_NUM_THREADS="1", PYTHONDONTWRITEBYTECODE="1")
for name in ["LEAN_PATH", "LEAN_SRC_PATH", "COMPARATOR_BWRAP"]:
    os.environ.pop(name, None)


def digest(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def require(b, reason):
    if not b:
        raise RuntimeError(reason)


def command(*argv):
    return sp.check_output(argv, text=True).strip()


def check_inputs():
    sp.run(["sha256sum", "--quiet", "-c", "inventory.sha256"], check=True)


def run(action, argv, **kw):
    print("Start", action, time.strftime("%F %T UTC", time.gmtime()), flush=True)
    start = time.monotonic()
    try:
        sp.run(["/usr/bin/time", "-f", "wall %e user %U sys %S RSS KiB %M exit %x",
                *argv], check=True, **kw)
    finally:
        print(action, "seconds", round(time.monotonic()-start, 3),
              "cgroup peak bytes so far", cg_read("memory.peak"), flush=True)


check_inputs()
inventory = digest(root / "inventory.sha256")
print("Inventory", inventory,
      "memory.max", cg_read("memory.max"),
      "cpu.max", cg_read("cpu.max"))
version = command("lean", "--version")
print(version, command("bwrap", "--version"))
require("version 4.36.0," in version and "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" in version, version)
prefix = Path(command("lean", "--print-prefix")).resolve()
ron = Path(os.environ["CON_RON"]).resolve(strict=True)
require(digest(ron) == "ef7244959fe53aa85dfab5ce08ae0d53c3830f24258871620c8c10957287d5de",
        "Unexpected con-ron")
print("Checker", ron, digest(ron))
cfg = json.loads((root / "comparator.json").read_text())
names = cfg["theorem_names"]
require(len(names) == len(set(names)) > 0, "Invalid roots")
require(cfg == dict(challenge_module="Challenge", solution_module="Solution",
                    theorem_names=names, permitted_axioms=["propext", "Classical.choice", "Quot.sound"]),
        "Unexpected configuration")
print("Checking", len(names), "targets", *names, flush=True)
# Builtin targets and primitiveTargets from Lake/CLI/Check.lean in Lean v4.36.0.
targets = ["Quot", "Quot.mk", "Quot.lift", "Quot.ind", *names, *cfg["permitted_axioms"],
           *("Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble "
             "Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList "
             "Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam "
             "semiOutParam outParam").split()]
sandbox = [shutil.which("bwrap"), "--unshare-all", "--die-with-parent", "--new-session",
           "--clearenv", "--ro-bind", "/usr", "/usr", "--symlink", "usr/lib", "/lib",
           "--symlink", "usr/lib64", "/lib64", "--symlink", "usr/bin", "/bin",
           "--proc", "/proc", "--dev", "/dev", "--tmpfs", "/tmp", "--chdir", "/tmp",
           "--setenv", "HOME", "/tmp", "--setenv", "LANG", "C.UTF-8",
           "--setenv", "LEAN_NUM_THREADS", "1", "--setenv", "LEAN_IMPORT_WORKERS", "1",
           "--setenv", "LEAN_ABORT_ON_PANIC", "1"]
files = {name: dest / (name + ".jsonl") for name in ("Challenge", "Solution")}
manifest = dest / "hashes.json"
if not args.existing:
    paths = [Path(v).resolve() for v in command("lake", "env", "printenv", "LEAN_PATH").split(os.pathsep) if v]
    lib = root / ".lake/build/lib/lean"
    require(paths.count(lib) == 1, "Project library missing")
    require(all(p == lib or p.is_relative_to(prefix) or
                p.is_relative_to(root / ".lake/packages") for p in paths), "Untrusted imports")
    mounts = [prefix, *[p for p in paths if p.is_dir() and not p.is_relative_to(prefix)]]
    export = [*sandbox, "--setenv", "PATH", str(prefix / "bin")+":/usr/bin",
              "--setenv", "LEAN_PATH", os.pathsep.join(map(str, paths))]
    for p in mounts:
        export += ["--ro-bind", p, p]
    for name, path in files.items():
        with path.open("xb") as f:
            run("export-" + name, [*export, prefix/"bin/leanexport", name, "--", *targets], stdout=f)
        print(name, path.stat().st_size, digest(path), flush=True)
    hashes = {name: digest(p) for name, p in files.items()}
    hashes["inventory"] = inventory
    with manifest.open("x") as f:
        json.dump(hashes, f, sort_keys=True, indent=2)
        f.write("\n")
else:
    hashes = json.loads(manifest.read_text())


def intact():
    require(inventory == hashes["inventory"], "Different project")
    for name, path in files.items():
        require(digest(path) == hashes[name], "Changed export " + name)
    print("Checked exports", hashes, flush=True)


intact()
if not args.only_export and args.existing != "con-ron":
    run("Lean", ["lake", "comparator", "--config", "comparator.json",
                 "--challenge-from-export", files["Challenge"],
                 "--solution-from-export", files["Solution"]])
    intact()
if not args.only_export and args.existing != "lean":
    rp = ron.parent.parent
    independent = [*sandbox, "--setenv", "PATH", str(ron.parent)+":/usr/bin"]
    if not rp.is_relative_to("/usr"):
        independent += ["--ro-bind", rp, rp]
    independent += ["--ro-bind", files["Solution"], "/Solution.jsonl"]
    run("con-ron", [*independent, ron, "--jobs=2", "--verified", "/Solution.jsonl"])
    intact()
check_inputs()
