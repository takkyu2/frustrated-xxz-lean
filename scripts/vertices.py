#!/usr/bin/env python3
"""Regenerate the 18 additional easy-plane endpoint witnesses, atlas, and interpolation modules.

Use --jobs to bound concurrent subprocesses; no Lean executable is invoked here.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
from pathlib import Path
import subprocess
import sys
from time import monotonic

def digest(path):
    return sha256(path.read_bytes()).hexdigest()

def seeds(s,group="mosaic"):
    return [f"scripts/{group}-seeds/{name}.json" for name in s.split()]

steps={
    "stone-shore":("mosaic",*seeds("SeaCrest RidgeRoot SlopeRoot HillTip SeaBase"),"--packed"),
    "stone-stream":("mosaic",*seeds("OutTip OutRoot GlenTip GlenRoot"),"--packed"),
    "stone-bank":("mosaic",*seeds("PlainTip PlainRoot Ridge"),"--packed","--reuse-ridge"),
    "sea-01":("diamond",*seeds("FloeTip FloeRoot LakeTip LakeRoot GulfTip GulfRoot","diamond")),
    "map-index":("mosaic_book","scripts/mosaic-seeds"),
    "bank-v2":("mosaic_stencil",),
    "tape-v2":("mosaic_balance",),
    "blend-v2":("blend",),
}
root=Path(__file__).resolve().parents[1]

def build(name,base):
    start=monotonic()
    d=base/name
    d.mkdir()
    m,*args=steps[name]
    cmd=[sys.executable,"-B",f"scripts/{m}.py",str(d/"J1J2"),*args]
    with (d/"generate.log").open("xb") as f:
        subprocess.run(cmd,cwd=root,stdout=f,check=True)
    files=sorted((d/"J1J2").iterdir())
    got="".join(f"{digest(f)}  J1J2/{f.name}\n" for f in files)
    record=root/"docs"/"manifests"/f"{name}.sha256"
    if got!=record.read_text():
        raise ValueError(f"File list or digest mismatch in {name}")
    if name=="blend-v2":
        for f in files:
            if f.read_bytes()!=(root/"J1J2"/f.name).read_bytes():
                raise ValueError("Checked-in source differs: "+f.name)
    (d/"sheets.sha256").write_text(got)
    print(name,len(files),sum(f.stat().st_size for f in files),"bytes",
        digest(record),round(monotonic()-start,2),"sec",flush=True)
    return len(files)

if __name__=="__main__":
    p=argparse.ArgumentParser()
    p.add_argument("out",type=Path)
    p.add_argument("--jobs",type=int,default=1)
    a=p.parse_args()
    dest=a.out.resolve()
    dest.mkdir()
    with ThreadPoolExecutor(a.jobs) as pool:
        print("Reproduced",sum(pool.map(lambda n:build(n,dest),steps)),"files")
