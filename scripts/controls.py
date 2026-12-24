#!/usr/bin/env python3
"""Generate exact Bernstein certificates for the easy-plane subregion.

The degree-six identity is verified by ring normalization in Lean; the integer
lists below only select which local inequalities to pass to linarith.
"""
from fractions import Fraction as F
from pathlib import Path
import sys

from packet import DATA, aggregate

J = [
    [[1,6,16,17,22],[0,1,22],[0,1,22],[0,1,22],[0,21,22],[0,21,22],[10,16,20,21,22]],
    [[1,3,16,17,22],[0,1,17,18,22],[0,1,2,18,22],[0,2,18,19,22],
     [0,5,19,20,22],[0,5,20,21,22],[10,16,20,21,22]],
    [[0,1,17,18,22],[2,5,6,17,18],[0,2,5,18,19],[0,2,18,19,22],
     [0,5,19,20,22],[0,5,20,21,22],[10,16,20,21,22]],
]
H = {0:'h.axial', 1:'h.antipodal', 2:'h.diag', 3:'h.tilted', 5:'h.vert',
     6:'h.cap.hf', 10:'h.cap.hf', 16:'h.side', **{17+i:'h.r'+str(i) for i in range(6)}}
H[6] = H[10] = 'abs_le.mp h.cap.hf'
H[16] = 'abs_le.mp h.side'


def value(x, t, u, c, d, e, f, q):
    k = F('.485')*x
    r = F('.31')+F('.245')*x
    p = (F('.238')+F('.05')*x)*(1-x)
    g = p*t
    a,b,z = map(F, ('.3589007','.2645295','.2448376'))
    s = F('1.898')*(1-x)**2+F('4.6933')*x*(1-x)+F('3.1215')*x**2
    excess = (2*c+k*d-g*(2*e+k*f)
              -F('.2673892')-F('.0562691')*k+g*(F('.2110353')+F('.0126182')*k))
    return ((4*r*(F('.0348')+F('.22')*c+F('.24')*e+q)
             - a*(c+k*d) - b*(d+k*c) - F('.0000002'))*(1-2*g)
            + (a*(e+k*f)-z*(f+k*e))*(g-2*u*p*p)
            - r*r*(a-F('.05247')*g-F('.07538')*u*p*p)-s*excess)


def control(t, u, v):
    # Interpolate (1+y)^6 F(y/(1+y)) in the Newton basis.
    row = [(1+i)**6*value(F(i,1+i), t, u, *v) for i in range(7)]
    a = [F(0)]*7
    p = [F(1)]
    for i in range(7):
        for j,x in enumerate(p):
            a[j] += x*row[0]
        row = [y-x for x,y in zip(row,row[1:])]
        p = [(x-i*y)/(i+1) for x,y in zip([0]+p,p+[0])]
    return a


def dec(x):
    d = 1
    while (d*x).denominator != 1:
        d *= 10
        assert d <= 10**50
    i = int(d*x)
    if d == 1:
        return str(i)
    return f"{i//d}."+str(i % d).zfill(len(str(d))-1)


def linear(v):
    s = ''
    for a,x in zip(v,['*c','*d','*e','*f','*Q','']):
        if a:
            s += ('-' if a < 0 else '+' if s else '')+dec(abs(a))+x
    return s


def render():
    code = """module

public import J1J2.PacketCurve

/- Generated with scripts/controls.py. -/
@[expose] public section
noncomputable section
namespace FrustratedXXZ.Packet

structure Walls (c d e f Q : ℝ) : Prop where
"""
    for i,a in enumerate(DATA):
        A,B,C,D,P = (F(x,10**7) for x in aggregate(a))
        code += f"  r{i} : {linear([A,B,C,D,-1])} ≤ {dec(P)}\n"
    code += """  axial : 2*c+d ≤ 1143/3200
  antipodal : 2*c-d ≤ 1/4
  diag : 2*e-f ≤ 1143/3200
  tilted : 2*e+f ≤ 1/4
  vert : 2*d-1/4 ≤ f
  cap : Quad.Bounded c d e f
  side : |Q| ≤ 0.1

variable {c d e f Q x : ℝ}
"""
    for label,t,u,sel in zip(['base','mid','high'],[0,F(1,2),1],[0,0,1],J):
        values = [control(t,u,[int(i==j) for j in range(5)]) for i in range(6)]
        code += f"""
set_option maxHeartbeats 5000000 in
theorem Walls.{label} (h : Walls c d e f Q) (hx : 0 ≤ x) (hu : x ≤ 1) :
    0 ≤ curve c d e f Q ({t}) {u} x := by
  have hn : 0 ≤ 1-x := sub_nonneg.mpr hu
"""
        for j,a in enumerate(zip(*values)):
            v = [e-a[-1] for e in a[:-1]]+[a[-1]]
            hs = ','.join(H[k] for k in sel[j])
            code += f"  have h{j} : (0:ℝ) ≤ {linear(v)} := by\n    linarith only [{hs}]\n"
        code += "  unfold curve freePart gain gauge payment ceiling excess Trial.Double.low\n"
        code += "  linear_combination\n    "+" +\n    ".join(
            f"(x^{i}*(1-x)^{6-i}) * h{i}" for i in range(7))+"\n"
    return code+"\nend FrustratedXXZ.Packet\n"


if __name__ == '__main__':
    path = Path(sys.argv[1])
    path.mkdir()
    (path/'PacketControls.lean').write_text(render())
