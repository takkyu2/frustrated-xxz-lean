#!/usr/bin/env python3
"""Generate orbit data for the 12-site cross window (a 4 x 4 grid with corners removed)."""
from pathlib import Path
import sys

from fold import Geometry

COORDS = [(x,y) for x in range(4) for y in range(4)
          if x in (1,2) or y in (1,2)]


def geometry():
    return Geometry('CrossMap', COORDS)


if __name__ == '__main__':
    path = Path(sys.argv[1])
    path.mkdir()
    geometry().emit(path)
