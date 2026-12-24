#!/usr/bin/env python3
"""Generate integer Gram witnesses for the 13-site diamond window without an eigensolver."""
from pathlib import Path
import itertools,json,sys
from diamond_map import COORDS,geometry
from fold import Witness

DEN=10**10
UNIT=16*2**40
ERR=2**43

def pairs():
    pts=COORDS
    group=[[pts.index((4-u if f else u,4-v if g else v))
            for x,y in pts for u,v in ([(y,x)] if r else [(x,y)])]
           for f,g,r in itertools.product(range(2),repeat=3)]
    blocks={}
    for i,(x,y) in enumerate(pts):
        for j,(a,b) in enumerate(pts[:i]):
            key=(tuple(sorted((abs(x-a),abs(y-b)),reverse=True)),
                 min(tuple(sorted((p[i],p[j]))) for p in group))
            blocks.setdefault(key,[]).append((i,j))
    assert len(blocks)==16
    return sorted(blocks.items())

def data(path):
    raw=json.loads(path.read_text())
    v,cap=raw['u'],raw['cap']
    assert len(v)==32 and all(type(t)==int for t in [*v,cap])
    return v,cap

def witness(path):
    v,cap=data(path)
    label=path.stem
    assert label.isascii() and label.isalnum()
    links=[]
    sums={}
    for k,((d,key),block) in enumerate(pairs()):
        assert UNIT%(2*len(block))==0
        scale=UNIT//(2*len(block))
        t,z=sums.get(d,(0,0))
        sums[d]=t+v[k+16],z+v[k]
        for i,j in block:
            if v[k] or v[k+16]:
                links.extend((s,r,scale*v[k+16],scale*v[k]) for s,r in [(i,j),(j,i)])
    print(label,sums,"cap",cap,"links",len(links),flush=True)
    return Witness('Oval'+label,geometry(),links,4*UNIT*cap-ERR*(1<<13),ERR)

if __name__=='__main__':
    out=Path(sys.argv[1]);out.mkdir()
    for src in sys.argv[2:]:
        witness(Path(src)).emit(out)
