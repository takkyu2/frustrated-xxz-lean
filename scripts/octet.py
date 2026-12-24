#!/usr/bin/env python3
"""Generate fixed signed eight-spin Gram witnesses using exact integer arithmetic only.

Pass a fresh output directory; all arithmetic checks are verified by the Lean kernel.
"""
from math import isqrt
from pathlib import Path
import sys

DATA = [
    (-2596093,1006391,193504,-825677,-643659,1069879,322118,-322118,45285,-45285,0,8441048,28104542,495148,11997665,-5199693,-8448251,1900315,-3150315,-1900399,25399,-312500,5220550),
    (-1854351,-1288813,235943,-1882151,-812388,605627,303664,-303664,43324,-43324,0,7555624,19681347,66657,8085667,-4344266,-3621840,947834,-2197834,-1424545,-450455,-312500,4091891),
    (-1607015,-3297468,662411,-3296081,-1289090,1289090,222297,-222297,-76991,76991,0,6522862,12590431,111692,4684867,-3016291,516291,469862,-1719862,-1285985,-589015,-312500,3354156),
    (-536901,-2217914,407521,-2172803,-627764,627764,84745,-84745,86001,-86001,0,6550728,11309618,-11093,4518434,-3027974,527974,-9583,-1240417,-1035636,-839364,-312500,2832932),
]
GROUPS = [
    [[2,0],[7,5]],
    [[2,1],[3,2],[5,4],[6,5]],
    [[4,1],[6,3]],
    [[5,2]],
    [[1,0],[3,0],[7,4],[7,6]],
    [[4,2],[5,1],[5,3],[6,2]],
    [[5,0],[7,2]],
    [[3,1],[6,4]],
    [[4,0],[6,0],[7,1],[7,3]],
    [[4,3],[6,1]],
    [[7,0]],
]
N = 256
S = 1 << 34
WIDTH = 36
RANK = 70
ERR = 6*S

def matrix(params):
    terms = []
    diag = [0]*N
    hop = [0]*N
    cap = (16*params[-1]-N*6)*S
    for a,b,group in zip(params[:11],params[11:22],GROUPS):
        unit = S * (4//len(group))
        for x,y in group:
            mask = (1 << x) ^ (1 << y)
            assert not hop[mask]
            hop[mask] = b*unit
            terms.append((x,y,b*unit,a*unit))
            for j in range(N):
                diag[j] += (-1 if 0 < (j & mask) < mask else 1) * a * unit
    return terms,diag,hop,cap

def gram(diag,hop,cap):
    rows = [None]*N
    peak = 0
    for q in range(9):
        sector = [i for i in range(N) if i.bit_count() == q]
        assert len(sector) <= RANK
        for k,i in enumerate(sector):
            v = []
            for j in sector[:k]:
                m = i^j
                a = -hop[m] if 0 < (i&m) < m else 0
                b = a-sum(x*y for x,y in zip(v,rows[j]))
                u = rows[j][len(v)]
                z = (2*b+u)//(2*u)
                peak = max(peak,abs(b-u*z))
                v.append(z)
            b = cap-diag[i]-sum(x*x for x in v)
            z = isqrt(b)
            assert z > 0
            peak = max(peak,b-z*z)
            rows[i] = v+[z]
    print("cap",cap,"max entry residual",peak,"limit",ERR,flush=True)
    assert peak <= ERR
    return rows

def packed(v,w,signed=True):
    u = 1<<(w-1) if signed else 0
    assert all(0 <= x+u < (1<<w) for x in v)
    return hex(sum((x+u)<<(w*i) for i,x in enumerate(v)))

def tree(v,base=0):
    if len(v)==1:
        return v[0]
    n = len(v)//2
    return (f"(bif Nat.ble i {base+n-1} then\n{tree(v[:n],base)}"
            f"\nelse\n{tree(v[n:],base+n)})")

def table(w,v,signed):
    # Small blocks keep source lines and integer literals short.
    a = [packed(v[j:j+32],w,signed) for j in range(0,N,32)]
    p = (f"(let r := Nat.mod i 32; let i := Nat.div i 32; "
         f"Nat.land (Nat.shiftRight {tree(a)} (Nat.mul {w} r)) {(1<<w)-1})")
    return f"(Int.ofNat ({p})) - {1<<(w-1)}" if signed else p

def render(idx):
    terms,b,h,cap = matrix(DATA[idx])
    rows = gram(b,h,cap)
    u = [packed(v+[0]*(RANK-len(v)),WIDTH) for v in rows]
    links = ",\n    ".join(f"⟨{x},{y},{t},{z},by decide⟩" for x,y,t,z in terms)
    mod = "FrustratedXXZ.Octet.Test"+str(idx)
    code = f"""module

public import J1J2.SectorProof

/- Integer Gram factors from scripts/octet.py. -/
@[expose] public section
namespace {mod}

open FrustratedXXZ.Sector

def terms : List (Link 8) :=
  [ {links} ]

def charge (i : ℕ) : ℕ :=
  {table(4,[i.bit_count() for i in range(N)],False)}

def row (i : ℕ) : ℕ :=
  {tree(u)}

def hops (i : ℕ) : ℤ :=
  {table(72,h,True)}

def field (i : ℕ) : ℤ :=
  {table(72,b,True)}

def sheet : Sheet :=
  ⟨⟨{WIDTH},80,{RANK},[⟨{RANK},{WIDTH},0⟩]⟩,7,charge,row,hops,field,{cap},{ERR}⟩

set_option maxRecDepth 16000
set_option maxHeartbeats 60000000
set_option Elab.async false

theorem labels : scan (data terms sheet) 8 0 := by decide +kernel

"""
    def join(d,k):
        if d == 4:
            return f"chunk{k}"
        return (f"(scan_pair _ {d-1} {k}\n  {join(d-1,k)} "
                f"{join(d-1,k+(1<<(d-1)))})")
    for i in range(0,N,16):
        code += f"theorem chunk{i} : scan (block sheet 8) 4 {i} := by decide +kernel\n\n"
    return code+f"""theorem checked : Accepted terms sheet :=
  ⟨by decide +kernel, labels, {join(8,0)}⟩

end {mod}
"""

if __name__ == '__main__':
    path = Path(sys.argv[1])
    path.mkdir()
    for i in range(len(DATA)):
        (path/f"Test{i}.lean").write_text(render(i))
