#!/usr/bin/env python3
"""Verify toolchain pins, specification boundaries, module headers, and import closures.

Run this script from the root of an assembled project (or the source repository
with --development to permit additional modules outside the Solution closure).
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

parser=argparse.ArgumentParser()
parser.add_argument("report",type=Path)
parser.add_argument("--development",action="store_true")
parser.add_argument("--packages",action="store_true")
parser.add_argument("--standard",action="store_true",help="Report a repository size overrun instead of rejecting it")
parser.add_argument("--metadata",action="store_true")
args=parser.parse_args()
report=args.report.resolve()
def require(b,s):
    if not b: raise SystemExit(s)
def digest(data):
    return hashlib.sha256(data).hexdigest()
def load(path):
    def pairs(xs):
        d=dict(xs)
        require(len(xs)==len(d),f"Duplicate key: {path}")
        return d
    return json.loads(Path(path).read_text(),object_pairs_hook=pairs)
def command(*args):
    return subprocess.check_output(args,text=True).strip()
def imports(s):
    return re.findall(r'^(?:(?:public|meta) )*import ([A-Za-z0-9_.]+)',s,re.M)
pins={"lean-toolchain":"582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a",
      "lakefile.toml":"017370f2203451bbdb2076dca0b95ab1118690c5c1128ec7b2327679467aff1e",
      "lake-manifest.json":"55e876be1223f85c1d31736d2a2e3d2cbf8442aa23d4b88605f1f6154ae8a7b1"}
for p,expected in pins.items():
    require(digest(Path(p).read_bytes())==expected,"Pin mismatch: "+p)
version=command("lean","--version")
require("version 4.36.0," in version and "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" in version,version)
print(version)
packages=load("lake-manifest.json")["packages"]
require([x["rev"] for x in packages if x["name"]=="mathlib"]==["fc4f59e577feb1a4956671bc04ac18aaaf8cd842"],"Mathlib pin")
if args.packages:
    for pkg in packages:
        root=Path(".lake/packages")/pkg["name"]
        require(command("git","-C",root,"rev-parse","HEAD")==pkg["rev"],f"Wrong revision {root}")
        require(not command("git","-C",root,"status","--porcelain","--untracked-files=no"),f"Dirty {root}")
        require(not command("git","-C",root,"ls-files","--others","--exclude-standard","--","*.lean"),f"Extra sources {root}")
        for name in ("J1J2","XY","XXZ","Solution","Challenge"):
            for base in (root,root/".lake/build/lib/lean"):
                for ext in ("",".lean",".olean"):
                    require(not (base/(name+ext)).exists(),f"Shadowing {name} in {base}")
    print("Checked",len(packages),"package revisions")
cfg=load("comparator.json")
axioms=["propext","Classical.choice","Quot.sound"]
names=cfg["theorem_names"]
require(names and len(names)==len(set(names)),"Empty or duplicate targets")
require(cfg==dict(challenge_module="Challenge",solution_module="Solution",theorem_names=names,
                  permitted_axioms=axioms),"Unexpected submission config")
spec=Path("Challenge.lean").read_text()
sol=Path("Solution.lean").read_text()
require(imports(spec)==["Mathlib"],"Independent specification required")
require(len(spec.splitlines())<=1000 and len(spec.encode())<=100*1024,"Challenge size limit")
decl=lambda s:["J1J2."+n for n in re.findall(r"^theorem\s+(\w+)",s,re.M)]
require(decl(spec)==names==decl(sol),"Public target mismatch")
require(spec.count("  sorry\n")==spec.count("sorry")==len(names),"Expected one slot per target")
ax=Path("Axioms.lean").read_text()
require(imports(ax)==["Solution"] and re.findall(r"^#print axioms (\S+)$",ax,re.M)==names,"Axiom coverage")
model=["J1J2."+n for n in re.findall(r"^(?:def|abbrev|instance(?: \(priority := high\))?)\s+(\w+)",spec,re.M)]
require(model and len(model)==len(set(model)),"Model inventory")
require(spec.split("namespace J1J2\n",1)[1].split("theorem ",1)[0]==
        sol.split("namespace J1J2\n",1)[1].split("theorem ",1)[0],"Model text differs")
print("Challenge:",len(spec.splitlines()),"lines",len(spec.encode()),"bytes",len(names),"targets",len(model),"named definitions")
if args.metadata:
    meta=load("formalization.yaml")
    require(meta["version"]=="v0.4" and meta["alignment"]["targets"]==names,"Metadata alignment")
    require(meta["project"]["license"]=="Apache-2.0" and meta["project"]["authors"] and
            meta["project"]["responsible_maintainers"],"Missing confirmed authors, maintainers or license")
def scan():
    for d,ds,fs in os.walk(".",followlinks=False):
        if d==".":ds[:]=[p for p in ds if p not in (".git",".lake")]
        for child in ds+fs:
            require(not Path(d,child).is_symlink(),f"Symlink {d}/{child}")
        for file in fs:
            p=Path(d,file)
            if p==Path(".git"): continue
            require(p.is_file(),f"Invalid path {p}")
            yield p
files=sorted(scan())
total=sum(p.stat().st_size for p in files)
print("Checkout bytes",total,"limit",500*2**20)
if total>500*2**20:
    require(args.standard,"Checkout size limit")
    print("Standard-kernel profile only: exceeds checkout limit")
ban=re.compile(r"\b(?:axiom|admit|unsafe|sorry|sorryAx|native_decide|ofReduceBool|ofReduceNat|extern|run_tac|implemented_by)\b")
top=(0,"")
graph={}
rows=[]
for p in files:
    if p.suffix!=".lean":continue
    data=p.read_bytes()
    s=data.decode()
    lines=len(s.splitlines())
    top=max(top,(lines,str(p)))
    require(s.startswith("module\n") and lines<=10000,f"Module/line limit: {p}")
    n=".".join(p.with_suffix("").parts)
    if n=="Challenge":s=s.replace("  sorry\n","")
    if n=="Axioms":s=s.replace("#print axioms ","")
    match=ban.search(s)
    require(not match,f"Forbidden token {match} in {p}")
    if p.parts[0]=="scripts" or n in ("Challenge","Axioms"):continue
    require(n=="Solution" or p.parts[0] in ("XY","XXZ","J1J2"),f"Unexpected module {p}")
    graph[n]=[]
    for dep in imports(s):
        if dep=="Mathlib" or dep.startswith("Mathlib."):continue
        require(dep.startswith(("J1J2.","XY.","XXZ.")),f"Unexpected import {dep} in {p}")
        graph[n].append(dep)
seen=set()
def visit(n,path):
    require(n in graph and n not in path,f"Missing or cyclic dependency {n}")
    if n in seen:return
    seen.add(n)
    for dep in graph[n]:visit(dep,path+[n])
visit("Solution",[])
extra=set(graph)-seen
if extra:
    print("Unused modules:",len(extra),sorted(extra)[:10])
    require(args.development,"Extra modules in final checkout")
for n in sorted(seen | {"Challenge","Axioms"}):
    p=Path(n.replace(".","/")+".lean")
    rows.append(digest(p.read_bytes())+"  "+str(p)+"\n")
print("Longest",*top,"Solution modules",len(seen))
print("Lean file inventory SHA256",digest("".join(rows).encode()))
report.mkdir(exist_ok=True,parents=True)
(report/"models.txt").write_text("".join(n+"\n" for n in model))
(report/"modules.txt").write_text("".join(n+"\n" for n in sorted(seen)))
(report/"lean.sha256").write_text("".join(rows))
