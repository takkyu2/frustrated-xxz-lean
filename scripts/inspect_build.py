#!/usr/bin/env python3
"""Audit the build artifacts produced by verify_batch.py without a preexisting project cache.

Run via lake env from the pinned workspace on trusted project sources only.
"""
import argparse, collections, hashlib, json, os, subprocess as sp
from pathlib import Path

p=argparse.ArgumentParser()
p.add_argument("src",type=Path)
p.add_argument("out",type=Path)
p.add_argument("surface",type=Path)
p.add_argument("trace",type=Path)
p.add_argument("roots",nargs="*")
a=p.parse_args()
src,out,report,trace=[q.resolve() for q in (a.src,a.out,a.surface,a.trace)]
assert not trace.exists()
def sha(f):
    with f.open("rb") as fh:
        return hashlib.file_digest(fh,"sha256").hexdigest()

def rel(n):
    return Path(n.replace(".","/")+".lean")

paths=[x for x in os.environ["LEAN_PATH"].split(os.pathsep)
       if x and Path(x).resolve()!=(Path.cwd()/".lake/build/lib/lean").resolve()]
if not all("/.lake/packages/" in x or "/lib/lean" in x and "/.elan/" in x for x in paths):
    raise SystemExit(f"Unexpected Lean path: {paths}")
lib=out/"lib"
env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(lib),*paths]),LEAN_NUM_THREADS="1",
         LEAN_IMPORT_WORKERS="1",OPENBLAS_NUM_THREADS="1",OMP_NUM_THREADS="1")
prefix=sp.check_output(["lean","--print-prefix"],text=True).strip()
inputs=json.loads((out/"inputs.json").read_text())
assert inputs["toolchain"]==sp.check_output(["lean","--version"],text=True).strip()
for name,digest in inputs["pins"].items():
    assert sha(src/name)==digest==sha(Path(name)),name
sp.run(["sha256sum","--quiet","-c","inventory.sha256"],cwd=src,check=True)
print(inputs["toolchain"],"inventory",sha(src/"inventory.sha256"))
completed={}
for line in (out/"completed.jsonl").read_text().splitlines():
    row=json.loads(line)
    name=row["name"]
    assert name not in completed and sha(src/rel(name))==inputs["sources"][name],name
    completed[name]=row
    for ext,digest in row["artifacts"].items():
        assert sha(lib/rel(name).with_suffix(ext))==digest,name
assert completed.keys()==inputs["sources"].keys()
assert {lib/rel(n).with_suffix(ext) for n,r in completed.items() for ext in r["artifacts"]}=={
    f for f in lib.rglob("*") if f.is_file()}
print("Build manifest",sha(out/"inputs.json"),"modules",len(completed),
      "seeded",sum("seed" in r for r in completed.values()))
def totals(roots):
    data={n:[float(x) for x in completed[n]["time"].split()] for n in roots}
    assert all(len(t)==5 and t[-1]==0 for t in data.values())
    largest=max(data,key=lambda n:data[n][3])
    print("modules",len(roots),"source bytes",sum((src/rel(n)).stat().st_size for n in roots),
          "CPU seconds including seed",round(sum(t[1]+t[2] for t in data.values()),2),
          "largest single RSS KiB",largest,int(data[largest][3]))
totals(completed)
batches=[json.loads(x) for x in (out/"batches.jsonl").read_text().splitlines()]
print("Fresh batches elapsed seconds",round(sum(t["elapsed"] for t in batches),3),
      "max fresh batch cgroup bytes",max(t["peak"] for t in batches))
print((out/"logs"/"Axioms.log").read_text(),flush=True)
cmd=["/usr/bin/time","-f","wall %e user %U sys %S RSS KiB %M exit %x",
     "lean","-j1",f"--load-dynlib={prefix}/lib/lean/libLake_shared.so","--run"]
sp.run([*cmd,"scripts/Interface.lean","comparator.json",report/"modules.txt",report/"models.txt"],
       env=env,cwd=src,check=True)
roots=a.roots or json.loads((src/"comparator.json").read_text())["theorem_names"]
sp.run([*cmd,"scripts/Trace.lean","Solution",trace,*roots],env=env,cwd=src,check=True)
sets=collections.defaultdict(set)
for line in trace.read_text().splitlines():
    n,m,_=line.split("\t",2)
    sets[n].add(m)
assert set(sets)==set(roots)
print("Trace SHA256",sha(trace))
for n in roots:
    print(n,end=" ")
    totals(sets[n])
print("Union",end=" ")
totals(set.union(*sets.values()))
if Path("/proc/self/cgroup").is_file():
    cg=Path("/sys/fs/cgroup")/Path("/proc/self/cgroup").read_text().strip().split("::")[-1].lstrip("/")
    if (cg/"memory.peak").is_file():
        print("Inspection cgroup peak bytes",(cg/"memory.peak").read_text().strip())
