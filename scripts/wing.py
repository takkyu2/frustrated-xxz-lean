#!/usr/bin/env python3
"""Generate the nine-site XY support witness at g = 0 with energy multiplier 11/5.

Only exact integer arithmetic is used; Sector and Fold verify the adjacency list,
signs, rounding error, projected Gram rows, and full coverage of all 512 configurations.
"""
from pathlib import Path
import sys
from fold import Geometry, Witness

SITES = [(0,1),(1,0),(1,1),(1,2),(2,1),(3,0),(3,1),(3,2),(4,1)]
ORBITS = [
    [(0,2),(6,8)], [(1,2),(2,3),(5,6),(6,7)], [(2,4),(4,6)],
    [(0,1),(0,3),(5,8),(7,8)], [(1,4),(3,4),(4,5),(4,7)],
    [(0,4),(4,8)], [(1,3),(5,7)], [(1,5),(3,7)], [(2,6)],
    [(1,6),(2,5),(2,7),(3,6)], [(1,7),(3,5)],
    [(0,6),(2,8)], [(0,5),(0,7),(1,8),(3,8)], [(0,8)]]
FIELD = [2996808665,987204523,-5759563456,-531218442,531218442,
         -377929537,-73940914,22088836,429781615,0,0,0,0,0]
HOP = [16204898492,23868584144,4719533205,-6110450594,4760939599,
       -2159047219,-4900389730,-957303925,7062922934,-1543038550,
       -913954579,-538986024,-1381751676,-672934743]
CAP = 5687647101
UNIT, ERR = 2**44, 2**43


def create(out):
    out.mkdir()
    geom = Geometry("WingMap", SITES)
    geom.emit(out)
    links = []
    for pts, t, z in zip(ORBITS, HOP, FIELD, strict=True):
        scale, r = divmod(UNIT, 2*len(pts))
        assert r == 0
        for i, j in pts:
            links.extend((u,v,t*scale,z*scale) for u,v in [(i,j),(j,i)])
    assert len(set((i,j) for i,j,_,_ in links)) == len(links) == 9*8
    w = Witness("Wing", geom, links, 4*UNIT*CAP - ERR*2**9, ERR)
    w.emit(out, split=False)


if __name__ == "__main__":
    create(Path(sys.argv[1]))
