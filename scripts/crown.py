#!/usr/bin/env python3
"""Generate fixed integer Gram inputs for the 12-site cross window.

All positions, signs, weights, Gram residuals, and spectral caps are verified
inside Lean by Fold; no numerical optimizer is required to regenerate them.
"""
import sys
from pathlib import Path

from cross_map import COORDS, geometry
from fold import Witness

DATA = {
    0: (378132028,-1142093412,-91091808,-94321816,482798594,-186524954,0,401953363,-401953363,0,0,0,634097358,14573660848,17432802259,-2012067304,-3649245908,-3647691147,-402653184,-639735123,-366897837,-301989888,-301989888,-301989888,3375630273),
    1: (-12016562,872337955,-1448427517,-58940408,578032704,-519092297,0,107429630,-107429630,0,0,0,-425731843,8755497371,5896244564,-1399070054,922014493,-294696374,-402653184,-832125785,-174507175,-301989888,-301989888,-301989888,1680885735),
    2: (307232329,-1320929231,-977286249,-116319084,359943800,-358672461,0,362982282,-362982282,0,0,0,384073898,13304158128,15091492986,-1848722737,-2664037198,-2984917853,-402653184,-721483137,-285149823,-301989888,-301989888,-301989888,3102617164),
    4: (252036525,-1645107563,-2411462523,-191149819,304917766,-531314961,0,286477557,-286477557,0,0,0,41200345,11006316479,11123344427,-1605213774,-987590370,-1808885164,-402653184,-752405216,-254227744,-301989888,-301989888,-301989888,2638319676),
    6: (308203007,-1764139168,-3282949745,-287931437,402586462,-396958469,0,250548245,-250548245,0,0,0,-66078486,9431613704,8228315241,-1462808705,15604523,-674100248,-402653184,-661996123,-344636837,-301989888,-301989888,-301989888,2323652930),
    8: (461723994,-2220560301,-3793157883,-421891249,700544921,-278653672,0,293081142,-293081142,0,0,0,-77835270,8602888342,7433069302,-1309085320,930453287,-393119904,-402653184,-761411987,-245220973,-301989888,-301989888,-301989888,2320233150),
}
UNIT = 16*2**34
DEN = 2**32
ERR = 2**39


def pairs():
    pos = COORDS
    group = [[pos.index((3-x if a else x,3-y if b else y))
              for x,y in ([(j,i) for i,j in pos] if t else pos)]
             for a in range(2) for b in range(2) for t in range(2)]
    blocks = {}
    for i,(x,y) in enumerate(pos):
        for j,(z,w) in enumerate(pos[:i]):
            key = (tuple(sorted([abs(x-z),abs(y-w)],reverse=True)),
                   min(tuple(sorted((p[i],p[j]))) for p in group))
            blocks.setdefault(key,[]).append((i,j))
    assert len(blocks)==12
    return [blocks[k] for k in sorted(blocks)]


def aggregate(v):
    return sum(v[12:15]), -sum(v[0:3]), sum(v[15:18]), sum(v[3:6]), v[-1]


def witness(idx):
    v = DATA[idx]
    links = []
    for k,p in enumerate(pairs()):
        assert UNIT % (2*len(p))==0
        scale = UNIT//(2*len(p))
        for i,j in p:
            for x,y in ((i,j),(j,i)):
                links.append((x,y,scale*v[k+12],scale*v[k]))
    links = [t for t in links if t[2] or t[3]]
    name = 'Panel'+str(idx)
    print(name, len(links), aggregate(v),flush=True)
    cap = 4*UNIT*v[-1] - ERR*(1<<12)
    return Witness(name,geometry(),links,cap,ERR)


if __name__=='__main__':
    out = Path(sys.argv[1])
    out.mkdir()
    ids = list(map(int,sys.argv[2:])) or list(DATA)
    for i in ids:
        witness(i).emit(out)
