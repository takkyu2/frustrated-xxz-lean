module

public import J1J2.CrownBudget

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Crown

open TorusFee TorusFee.Moment Sharp Octet

variable {ω : State} {K g r c d e f x y Q : ℝ}

def anchor (K g : ℝ) := 0.268315455 + 0.057217430*K - g*(0.208403675 + 0.009245668*K)
def ridge (K g : ℝ) := 0.262880000 + 0.067143464*K - g*(0.195675058 + 0.015950177*K)

def gauge (x : ℝ) := 0.296+0.292*x
def ceiling (x : ℝ) := (0.259+0.070*x)*(1-x)
def frontier (K : ℝ) := ceiling (K/0.63)
def payment (x : ℝ) :=
  2.195425*(1-x)^3+8.423679*x*(1-x)^2+9.977522*x^2*(1-x)+0.170903*x^3
def payment2 (x : ℝ) := 4.577732*x^3
def excess2 (K g c d e f : ℝ) :=
  2*c+K*d-g*(2*e+K*f) - ridge K g
def excess (K g c d e f : ℝ) :=
  2*c+K*d-g*(2*e+K*f) - anchor K g

def gain (e f x : ℝ) := 0.28286271*(e+0.63*x*f)-0.21827995*(f+0.63*x*e)
def freePart (c d e Q x : ℝ) :=
  4*gauge x*(0.021484375+0.1953125*c+0.1796875*e+Q-1/5000) -
    (0.28286271*(c+0.63*x*d)+0.23566516*(d+0.63*x*c)+0.0000002)

def curve (c d e f Q t u x : ℝ) :=
  freePart c d e Q x * (1-2*t*ceiling x) +
    gain e f x*(t*ceiling x-2*u*(ceiling x)^2) -
    (gauge x)^2*(0.28286271-0.02259783*t*ceiling x-0.04953463*u*(ceiling x)^2) -
    payment x*excess (0.63*x) (t*ceiling x) c d e f -
    payment2 x*excess2 (0.63*x) (t*ceiling x) c d e f

theorem quadratic {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1)
    (ha : 0 ≤ curve c d e f Q 0 0 x)
    (hb : 0 ≤ curve c d e f Q (1/2) 0 x)
    (hc : 0 ≤ curve c d e f Q 1 1 x) :
    0 ≤ curve c d e f Q z (z^2) x := by
  have hn : 0 ≤ 1-z := sub_nonneg.mpr hz'
  unfold curve excess excess2 anchor ridge at *
  linear_combination (1-z)^2 * ha + (2*z*(1-z)) * hb + z^2 * hc

theorem frontier_le (hk : 0 ≤ K) : frontier K ≤ 0.259 := by
  unfold frontier ceiling
  linarith only [show 0 ≤ K/0.63 by positivity,sq_nonneg (K/0.63)]

end Crown
end FrustratedXXZ
