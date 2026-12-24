module

public import J1J2.OctBudget
public import J1J2.QuadCurve

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Octet

open Sector

variable {ω : State} {K g c d e f Q x : ℝ}

def gauge (x : ℝ) := 0.32+0.23*x
def ceiling (x : ℝ) := 0.215*(1-x)
def payment (x : ℝ) := 1.7868*(1-x)^2+4.1056*x*(1-x)+2.7515*x^2

def gain (e f x : ℝ) := 0.3557*(e+0.46*x*f)-0.25375*(f+0.46*x*e)
def freePart (c d e Q x : ℝ) :=
  4*gauge x*(1/32+9*c/32+e/4+Q-1/5000) -
    (0.3557*(c+0.46*x*d)+0.2844*(d+0.46*x*c)+0.00014)

def curve (c d e f Q t u x : ℝ) :=
  freePart c d e Q x * (1-2*t*ceiling x) +
    gain e f x*(t*ceiling x-2*u*(ceiling x)^2) -
    (gauge x)^2*(0.3557-0.01995*t*ceiling x) -
    payment x*Quad.excess (0.46*x) (t*ceiling x) c d e f

set_option maxHeartbeats 4500000 in
theorem interpolate_curve (c d e f Q t u x : ℝ) :
    Quad.interpolate (curve c d e f Q t u) x = curve c d e f Q t u x := by
  unfold Quad.interpolate curve freePart gain gauge ceiling payment Quad.excess Quad.trial
  ring

theorem evaluation {t u : ℝ} (h : Quad.Controls (curve c d e f Q t u)) (hx : 0 ≤ x) (hu : x ≤ 1) :
    0 ≤ curve c d e f Q t u x := by
  rw [← interpolate_curve]
  exact Quad.interp_nonneg h hx hu

theorem quadratic {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1)
    (ha : 0 ≤ curve c d e f Q 0 0 x)
    (hb : 0 ≤ curve c d e f Q (1/2) 0 x)
    (hc : 0 ≤ curve c d e f Q 1 1 x) :
    0 ≤ curve c d e f Q z (z^2) x := by
  have hn : 0 ≤ 1-z := sub_nonneg.mpr hz'
  unfold curve Quad.excess Quad.trial at *
  linear_combination (1-z)^2 * ha + (2*z*(1-z)) * hb + z^2 * hc

end Octet
end FrustratedXXZ
