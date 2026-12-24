#!/usr/bin/env python3
"""Generate exact Bernstein certificates for the easy-plane subregion.

The degree-six identity is verified by ring normalization in Lean; the integer
lists below only select which local inequalities to pass to linarith.
"""
from fractions import Fraction as F
from pathlib import Path
import sys

from crown import DATA, aggregate, DEN
from controls import dec,linear

J = [[[0,1,17,18],[0,3,18,21,22],[0,18,21,22],[0,18,22],[10,16,18,21,22],[0,18,22],[0,8,22]],
     [[0,1,3,17,18],[0,3,18,19,20],[0,3,18,20,21],[0,3,18,20,21],[0,2,18,21,22],[0,2,18,21,22],[0,8,22]],
     [[1,4,10,11,17],[0,5,17,19,20],[5,16,18,19,20],[0,2,5,18,20],[0,5,18,20,21],[0,2,5,21,22],[0,8,22]]]
H = {0:'h.axial', 1:'h.antipodal', 2:'h.diag', 3:'h.tilted', 4:'h.plane', 5:'h.vert',
     8:'abs_le.mp h.cap.hd', 10:'abs_le.mp h.cap.hf', 11:'abs_le.mp h.side', 16:'abs_le.mp h.side',
     **{17+i:'h.r'+str(i) for i in range(6)}}


def value(x, t, u, c, d, e, f, q):
    k = F('.63')*x
    r = F('.296')+F('.292')*x
    p = (F('.259')+F('.070')*x)*(1-x)
    g = p*t
    a,b,z = map(F, ('.28286271','.23566516','.21827995'))
    s = F('2.195425')*(1-x)**3+F('8.423679')*x*(1-x)**2+F('9.977522')*x*x*(1-x)+F('.170903')*x**3
    energy = 2*c+k*d-g*(2*e+k*f)
    low = F('.268315455')+F('.057217430')*k-g*(F('.208403675')+F('.009245668')*k)
    high = F('.262880000')+F('.067143464')*k-g*(F('.195675058')+F('.015950177')*k)
    return ((4*r*(F('.021284375')+F('.1953125')*c+F('.1796875')*e+q)
             - a*(c+k*d) - b*(d+k*c) - F('.0000002'))*(1-2*g)
            + (a*(e+k*f)-z*(f+k*e))*(g-2*u*p*p)
            - r*r*(a-F('.02259783')*g-F('.04953463')*u*p*p)
            - s*(energy-low)-F('4.577732')*x**3*(energy-high))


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


def render():
    code = """module

public import J1J2.CrownCurve

/- Generated with scripts/crown_controls.py. -/
@[expose] public section
noncomputable section
namespace FrustratedXXZ.Crown

structure Walls (c d e f Q : ℝ) : Prop where
"""
    for i,a in enumerate(DATA.values()):
        A,B,C,D,P = (F(x,DEN) for x in aggregate(a))
        code += f"  r{i} : {linear([A,B,C,D,-1])} ≤ {dec(P)}\n"
    code += """  axial : 2*c+d ≤ 1143/3200
  antipodal : 2*c-d ≤ 1/4
  diag : 2*e-f ≤ 1143/3200
  tilted : 2*e+f ≤ 1/4
  plane : 2*c-1/4 ≤ e
  vert : 2*d-1/4 ≤ f
  cap : Quad.Bounded c d e f
  side : |Q| ≤ 0.134765625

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
            hs = ','.join([H[k] for k in sel[j]]+['abs_le.mp h.cap.he','abs_le.mp h.cap.hf'])
            code += f"  have h{j} : (0:ℝ) ≤ {linear(v)} := by\n    linarith only [{hs}]\n"
        code += "  unfold curve freePart gain gauge payment payment2 ceiling excess excess2 anchor ridge\n"
        code += "  linear_combination\n    "+" +\n    ".join(
            f"(x^{i}*(1-x)^{6-i}) * h{i}" for i in range(7))+"\n"
    return code+"\nend FrustratedXXZ.Crown\n"


if __name__ == '__main__':
    path = Path(sys.argv[1])
    path.mkdir()
    (path/'CrownControls.lean').write_text(render())
