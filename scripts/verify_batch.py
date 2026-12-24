#!/usr/bin/env python3
"""Build a frozen Lean closure without relying on a preexisting project cache.

Invoke via:
  lake env python3 -B scripts/verify_batch.py SRC OUT ROOT ...

The only permitted external packages are those on the locked Lake search path.
An optional --seed may come from a separate clean build of a subset of the same
sources; only identical source-and-parent closures are reused. An optional
--runner wrapper may be passed on hosts that schedule resource slices externally.
"""
from pathlib import Path
from collections import defaultdict
import argparse, hashlib, heapq, json, os, re, shutil, subprocess as sp, sys, time

p=argparse.ArgumentParser()
p.add_argument("src",type=Path)
p.add_argument("out",type=Path)
p.add_argument("roots",nargs="+")
p.add_argument("--jobs",type=int,default=8)
p.add_argument("--seconds",type=float,default=0,help="Optional batch wall-time cap in seconds (0 = unlimited)")
p.add_argument("--mem-gib",type=int,default=0,help="Memory cap in GiB (0 = auto-detect from cgroup or /proc/meminfo)")
p.add_argument("--runner",type=Path,help="Optional external batch wrapper")
p.add_argument("--mode",choices=("bulk","solo","check","profile"),default="bulk")
p.add_argument("--seed",type=Path)
p.add_argument("--defer-pid",type=int)
p.add_argument("--prefer",action="append",default=[])
p.add_argument("--slice",action="store_true")
p.add_argument("--resume",action="store_true")
a=p.parse_args()
src,out=a.src.resolve(),a.out.resolve()
lib=out/"lib"
logs=out/"logs"
if not a.slice:
    if out.exists() and not a.resume:
        raise SystemExit("Select an empty destination or use --resume for this same input.")
    lib.mkdir(exist_ok=a.resume,parents=True)
    logs.mkdir(exist_ok=a.resume,parents=True)
    print("lean",sp.check_output(["lean","--version"],text=True).strip(),flush=True)
    if a.runner:
        while True:
            cmd=[str(a.runner),a.mode,sys.executable,"-B",*sys.argv,"--slice"]
            result=sp.run(cmd,check=False).returncode
            if result!=42:
                sys.exit(result)
cg = None
if Path("/proc/self/cgroup").is_file():
    cg_rel = Path("/proc/self/cgroup").read_text().strip().split("::")[-1].lstrip("/")
    cand = Path("/sys/fs/cgroup") / cg_rel
    if cand.is_dir():
        cg = cand
def detect_memlimit():
    if a.mem_gib > 0:
        return a.mem_gib
    if cg and (cg / "memory.max").is_file():
        val = (cg / "memory.max").read_text().strip()
        if val.isdigit():
            return int(val) // 2**30
    return int(re.search(r"MemTotal:\s+(\d+)", Path("/proc/meminfo").read_text())[1]) // 1048576
def detect_cpu_limit():
    if cg and (cg / "cpu.max").is_file():
        parts = (cg / "cpu.max").read_text().split()
        if len(parts) == 2 and parts[0].isdigit() and parts[1].isdigit():
            return min(a.jobs, int(parts[0]) // int(parts[1]))
    return min(a.jobs, os.cpu_count() or 1)
memlimit = detect_memlimit()
limit = detect_cpu_limit()
if limit<=0: raise SystemExit("Need at least one CPU")
start=time.monotonic()
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def now():
    return time.strftime("%Y-%m-%d %H:%M:%S",time.gmtime())
def ram():
    return int(re.search(r"MemAvailable:\s+(\d+)",Path("/proc/meminfo").read_text())[1])/1048576
def safe_path(name):
    if not re.fullmatch(r"[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*",name):
        raise SystemExit(f"Invalid module name {name}")
    return Path(name.replace(".","/")+".lean")
files,parents,children={}, {}, defaultdict(set)
def visit(name):
    if name in files: return
    rel=safe_path(name)
    fp=src/rel
    if fp.is_symlink(): raise SystemExit(f"Symlink: {rel}")
    data=fp.read_bytes()
    if not data.startswith(b"module\n"): raise SystemExit(f"Missing module {rel}")
    files[name]=hashlib.sha256(data).hexdigest()
    imported=set(re.findall(rb"^(?:(?:public|meta) )*import ([A-Za-z0-9_.]+)",data,re.M))
    parents[name]={s.decode() for s in imported if not s.startswith((b"Mathlib",b"Lean",b"Lake"))}
    for dep in sorted(parents[name]):
        children[dep].add(name)
        visit(dep)
for root in a.roots:
    visit(root)
previous=out/"inputs.json"
fingerprint=dict(sources=files,pins={f:sha(Path(f)) for f in ["lakefile.toml","lean-toolchain","lake-manifest.json"]},
                 toolchain=sp.check_output(["lean","--version"],text=True).strip())
if previous.exists():
    if json.loads(previous.read_text())!=fingerprint: raise SystemExit("Frozen inputs changed")
else:
    previous.write_text(json.dumps(fingerprint,sort_keys=True,indent=1)+"\n")
manifest=hashlib.sha256(previous.read_bytes()).hexdigest()
history=out/"completed.jsonl"
done={}
suffixes=(".olean",".olean.private",".olean.server",".ir",".ir.sig")
def objects(base,n):
    rel=safe_path(n)
    return {s:base/rel.with_suffix(s) for s in suffixes if (base/rel.with_suffix(s)).is_file()}
def objsha(base,n):
    output=objects(base,n)
    if ".olean" not in output: raise SystemExit(f"No object: {n}")
    return {s:sha(f) for s,f in output.items()}

def record(row):
    with history.open("a") as f: f.write(json.dumps(row,sort_keys=True)+"\n")
    done[row["name"]]=row

if history.exists():
    for line in history.read_text().splitlines():
        row=json.loads(line)
        name=row["name"]
        if name in done or name not in files or not all(x in done for x in parents[name]):
            raise SystemExit(f"Unordered completion record {name}")
        if not (lib/safe_path(name).with_suffix(".olean")).is_file():
            raise SystemExit(f"Missing object: {name}")
        done[name]=row

defer=set()
seeded=0
if a.seed:
    seed=a.seed.resolve()
    old=json.loads((seed/"inputs.json").read_text())
    if any(old[key]!=fingerprint[key] for key in ("toolchain","pins")):
        raise SystemExit("Seed built with different toolchain or manifest")
    if a.defer_pid and Path(f"/proc/{a.defer_pid}").exists():
        defer=old["sources"].keys() & files.keys()
    for line in (seed/"completed.jsonl").read_text().splitlines():
        row=json.loads(line)
        n=row["name"]
        if n in done or n not in files: continue
        if files[n]!=old["sources"][n] or not all(x in done and
            done[x].get("seed")==str(seed) for x in parents[n]): continue
        source=seed/"lib"
        hashes=objsha(source,n)
        if ("artifacts" in row and row["artifacts"]!=hashes) or hashes[".olean"]!=row["olean"]:
            raise SystemExit("Seed hash mismatch: "+n)
        for s,f in objects(source,n).items():
            dest=lib/f.relative_to(source)
            dest.parent.mkdir(exist_ok=True,parents=True)
            with f.open("rb") as inp, dest.open("xb") as outp:
                shutil.copyfileobj(inp,outp)
        if objsha(lib,n)!=hashes: raise SystemExit("Copy mismatch: "+n)
        record(dict(row,artifacts=hashes,seed=str(seed)))
        seeded+=1
defer.difference_update(done)
paths=[x for x in os.environ["LEAN_PATH"].split(os.pathsep)
       if x and Path(x).resolve()!=(Path.cwd()/".lake/build/lib/lean").resolve()]
if not all("/.lake/packages/" in x or "/lib/lean" in x and "/.elan/" in x for x in paths):
    raise SystemExit(f"Unexpected Lean path: {paths}")
env=dict(os.environ,LEAN_PATH=os.pathsep.join([str(lib),*paths]),LEAN_NUM_THREADS="1",
         LEAN_IMPORT_WORKERS="1",OPENBLAS_NUM_THREADS="1",OMP_NUM_THREADS="1")
# Conservative per-module memory reservations (GiB) used by the scheduler.
def reserve(name):
    rel=safe_path(name)
    group,stem=rel.parent.name,rel.stem
    # Reserve the available worker budget when compiling top-level root modules.
    if stem in ("Solution","Interface","Axioms","Results"): return min(36,memlimit-6)
    if group=="J1J2":
        # Large mosaic identity blocks (up to 8,495 tags) require extra headroom
        # compared to ordinary blocks.
        if stem.startswith("Stone"):
            if stem.endswith("Sum"):return 23
            if stem.endswith("Cache"):return 16
            if stem.endswith("Base"):return 13
            if stem.endswith("Gate"):return 10
        if stem.startswith("Atlas") and "Bill" in stem:return 17
        if stem.startswith("PlaneXYBill"):return 17
        if re.search(r"Block6_\d+$",stem):return 10
    if group=="Concert" and stem.startswith("VectorBand"):
        size=(src/rel).stat().st_size
        return 17 if size>960000 else 11 if size>230000 else 8
    if group in ("Pigment","Chord","Surf","Concert","Tiled","SpinData"):
        return 11 if stem.startswith(("Moments","Final","ScalarBand")) else 6
    if group=="Atlas":
        return 25 if "By" in stem and (src/rel).stat().st_size>235000 else 12
    if group=="Measures": return 20
    if group=="SheetData": return 54 if "Payment" in stem else 25
    if stem in ("Receipt0","PrismRate") or stem.startswith("PlaneCentre"):return 24
    return 8
rank={}
def length(name):
    if name not in rank:rank[name]=1+max((length(ch) for ch in children[name]),default=0)
    return rank[name]
prio={}
def prefer(n,i):
    if n in prio: return
    prio[n]=i
    for d in parents[n]:prefer(d,i)
for i,n in enumerate(a.prefer):
    if n not in files: raise SystemExit("Not among these dependencies: "+n)
    prefer(n,i)
indeg={n:sum(dep not in done for dep in parents[n]) for n in files.keys()-done.keys()}
ready=defaultdict(list)
def enqueue(n):
    if n in defer:return
    heapq.heappush(ready[reserve(n)],(prio.get(n,len(prio)),-length(n),n))
for n,d in indeg.items():
    if not d:enqueue(n)
active={}
failed=[]
print(now(),"start",len(done),"/",len(files),manifest,"mem GiB",round(ram(),1),
      "newly seeded",seeded,"defer",len(defer),"quota",limit,"ram cap",memlimit,flush=True)
first=len(done)
while len(done)<len(files):
    spare=min(ram()-38,memlimit-6-sum(q[2] for q in active.values()))
    while len(active)<limit and not failed and (a.seconds<=0 or time.monotonic()-start<a.seconds):
        can=[(v[0],k) for k,v in ready.items() if v and k<=spare]
        if not can: break
        _,bucket=min(can)
        _,_,name=heapq.heappop(ready[bucket])
        rel=safe_path(name)
        obj=lib/rel.with_suffix(".olean")
        obj.parent.mkdir(exist_ok=True,parents=True)
        cmd=["/usr/bin/time","-o",str(logs/(name+".time")),"-f","%e %U %S %M %x",
            "lean","-j1","-DElab.async=false","-DautoImplicit=false","-Dpp.unicode.fun=true",str(rel),"-o",str(obj)]
        with (logs/(name+".log")).open("wb") as f:
            worker=sp.Popen(cmd,env=env,cwd=src,stdout=f,stderr=sp.STDOUT)
        active[worker.pid]=(worker,name,reserve(name))
        spare-=reserve(name)
    if not active:break
    pid,rc=os.wait()
    job,n,_=active.pop(pid)
    job.returncode=os.waitstatus_to_exitcode(rc)
    if job.returncode:
        failed.append(n)
        print("FAIL",n,(logs/(n+".log")).read_text()[-3200:],flush=True)
        continue
    timefile=(logs/(n+".time")).read_text().strip()
    rel=safe_path(n)
    if sha(src/rel)!=files[n]:raise SystemExit("Changed during build: "+n)
    hashes=objsha(lib,n)
    record(dict(name=n,time=timefile,olean=hashes[".olean"],artifacts=hashes))
    if len(done)%50==0 or n in a.prefer or n in a.roots:print(now(),len(done),n,timefile,flush=True)
    for v in children[n]:
        indeg[v]-=1
        if not indeg[v]:enqueue(v)
elapsed=round(time.monotonic()-start,3)
peak=int((cg/"memory.peak").read_text()) if (cg and (cg/"memory.peak").is_file()) else 0
with (out/"batches.jsonl").open("a") as f:
    f.write(json.dumps(dict(utc=now(),start=first,end=len(done),jobs=limit,elapsed=elapsed,
                            peak=peak,seeded=seeded,failed=failed))+"\n")
print(now(),"end",len(done),"/",len(files),"jobs",limit,"wall",elapsed,"peak bytes",peak,flush=True)
if failed:sys.exit(1)
if len(done)==len(files):
    for n,row in done.items():
        if objsha(lib,n)!=row["artifacts"]: raise SystemExit("Object changed: "+n)
    print("Finished",manifest,flush=True)
    sys.exit(0)
if defer and not any(ready.values()):
    print("Waiting for prior clean build to finish. Resume after that job exits.",flush=True)
    sys.exit(75)
if len(done)==first:raise SystemExit("No dispatchable job")
sys.exit(42)
