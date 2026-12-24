module

public import J1J2.BlendPatch
public import J1J2.DiamondCurve

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Blend

variable {I : Type} [Fintype I] {K g c d e f : ℝ} {ω : State}

open Diamond Stencil TorusFee


def scale : ℤ := 18446744073709551616

structure Test where
  a : ℤ
  b : ℤ
  h : ℤ
  j : ℤ

def Test.trial (p : Test) : Trial :=
  ⟨p.a/1000000000,p.b/1000000000,p.h/1000000000,p.j/1000000000⟩

/-- The mass has denominator 2^64. The slope multiplier is in units of
10⁻⁷ and the required order in units of 10⁻⁴. -/
structure Stamp where
  q : Stencil.Trace
  fee : Fee
  t : Facet
  p : Test
  mass : ℤ
  goal : ℤ
  m : ℤ

namespace Stamp

variable (s : Stamp)

def base : Row :=
  ⟨(1000000*(s.q.zero-4*s.t.cap)-40000000000+4*s.m*s.p.a)*scale -
      4000000000000*s.mass*s.goal,
   (4000000*(s.q.first+s.t.x)-100000000*s.fee.X-8000000000*s.m)*scale,
   (-4000000*s.t.z-100000000*s.fee.Y)*scale,
   4000000*(s.q.second+s.t.y)*scale,
   4000000*s.t.v*scale⟩

def anis : Row :=
  ⟨4*s.m*s.p.b*scale,-100000000*s.fee.Y*scale,
    (-100000000*s.fee.X-4000000000*s.m)*scale,0,0⟩

def exchange : Row :=
  ⟨-4*s.m*s.p.h*scale,0,0,
    (100000000*s.fee.X+8000000000*s.m)*scale,-100000000*s.fee.Z*scale⟩

def joint : Row :=
  ⟨-4*s.m*s.p.j*scale,0,0,-100000000*s.fee.Z*scale,
    (100000000*s.fee.X+4000000000*s.m)*scale⟩

def constant (a : ℤ) : Row := ⟨a*100000000*scale,0,0,0,0⟩

def card (w : ℤ) : Card :=
  ⟨(s.base.plus (constant (-s.fee.P))).byInt w, s.anis.byInt w,
   ((s.exchange.plus (s.base.byInt (-2))).plus (constant s.fee.B)).byInt w,
   (s.joint.plus (s.anis.byInt (-2))).byInt w,
   ((s.exchange.byInt (-2)).plus (constant s.fee.H)).byInt w,
   s.joint.byInt (-2*w)⟩

def beta := (s.goal:ℝ)/10000
def mu := (s.mass:ℝ)/18446744073709551616

def lower (c d e f : ℝ) :=
  ((s.t.x:ℝ)*c-s.t.z*d+s.t.y*e+s.t.v*f-s.t.cap)/10000000000

def estimate (K g c d e f : ℝ) :=
  short s.q c e + s.lower c d e f - s.mu*s.beta - 0.000001 -
    s.fee.bill K g c d e f / 4 - (s.m:ℝ)/10000000*s.p.trial.excess K g c d e f

set_option maxHeartbeats 2800000 in
theorem expand (h : g < 1/2) (w : ℤ) :
    (s.card w).value K g g c d e f =
      w * 40000000000000000 * 18446744073709551616 * (1-2*g) * s.estimate K g c d e f := by
  simp only [card,Card.value,Row.read_plus,Row.read_int]
  simp only [base,anis,exchange,joint,constant,
    Row.read,scale,estimate,lower,mu,beta,short,Fee.bill,paid,Trial.excess,Test.trial]
  push_cast
  have hn : 1-2*g ≠ 0 := by linarith only [h]
  have hr := div_mul_cancel₀
    ((s.fee.P:ℝ)/100000000-g*(s.fee.B/100000000)-g^2*(s.fee.H/100000000)) hn
  linear_combination ((w:ℝ)*10000000000000000*18446744073709551616) * hr
end Stamp

end Blend
end FrustratedXXZ
