#!/usr/bin/env python3
"""Generate orbit data for the 13-site diamond window (taxicab distance at most two)."""
from pathlib import Path
import sys

from fold import Geometry

COORDS = [(x,y) for x in range(5) for y in range(5)
          if abs(x-2)+abs(y-2) <= 2]


def geometry():
    return Geometry('DiamondMap', COORDS)


if __name__ == '__main__':
    path = Path(sys.argv[1])
    path.mkdir()
    geometry().emit(path)
