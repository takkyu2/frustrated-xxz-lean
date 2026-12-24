module

public import J1J2.QuadBudget

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Quad

open TorusFee

variable {ω : State} {c d e f K g r X Y Z x : ℝ}

def gauge (x : ℝ) := 0.35+0.15*x
def ceiling (x : ℝ) := 0.155*(1-x)
def payment (x : ℝ) := 0.7804*(1-x)^2+2.083*x*(1-x)+1.7394*x^2

def freePart (c d e x : ℝ) :=
  gauge x*(0.2492+2*c+e) - (0.538*(c+0.365*x*d)+0.3745*(d+0.365*x*c)+0.00024)

def gain (e f x : ℝ) := 0.538*(e+0.365*x*f)-0.27725*(f+0.365*x*e)

/-- At (t,u)=(z,z²) the diagonal coupling equals z times the local ceiling.
The middle control uses (1/2,0). -/
def curve (c d e f t u x : ℝ) :=
  freePart c d e x * (1-2*t*ceiling x) +
    gain e f x*(t*ceiling x-2*u*(ceiling x)^2) -
    (gauge x)^2*(0.538-0.032*t*ceiling x) -
    payment x*excess (0.365*x) (t*ceiling x) c d e f

def Controls (F : ℝ → ℝ) :=
  0 ≤ F 0 ∧
  0 ≤ -13*F 0+48*F (1/4)-36*F (1/2)+16*F (3/4)-3*F 1 ∧
  0 ≤ 13*F 0-64*F (1/4)+120*F (1/2)-64*F (3/4)+13*F 1 ∧
  0 ≤ -3*F 0+16*F (1/4)-36*F (1/2)+48*F (3/4)-13*F 1 ∧
  0 ≤ F 1

def interpolate (F : ℝ → ℝ) (x : ℝ) :=
  (1-x)^4*F 0 +
    (1-x)^3*x/3*(-13*F 0+48*F (1/4)-36*F (1/2)+16*F (3/4)-3*F 1) +
    (1-x)^2*x^2/3*(13*F 0-64*F (1/4)+120*F (1/2)-64*F (3/4)+13*F 1) +
    (1-x)*x^3/3*(-3*F 0+16*F (1/4)-36*F (1/2)+48*F (3/4)-13*F 1) + x^4*F 1

theorem interp_nonneg {F : ℝ → ℝ} (h : Controls F) (hx : 0 ≤ x) (hu : x ≤ 1) :
    0 ≤ interpolate F x := by
  have hp : 0 ≤ 1-x := sub_nonneg.mpr hu
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  unfold interpolate
  exact add_nonneg (add_nonneg (add_nonneg (add_nonneg
    (mul_nonneg (by positivity) h1) (mul_nonneg (by positivity) h2))
    (mul_nonneg (by positivity) h3)) (mul_nonneg (by positivity) h4))
    (mul_nonneg (by positivity) h5)

set_option maxHeartbeats 4500000 in
theorem interpolate_curve (c d e f t u x : ℝ) :
    interpolate (curve c d e f t u) x = curve c d e f t u x := by
  unfold interpolate curve freePart gain gauge ceiling payment excess trial
  ring

theorem evaluation {t u : ℝ} (h : Controls (curve c d e f t u)) (hx : 0 ≤ x) (hu : x ≤ 1) :
    0 ≤ curve c d e f t u x := by
  rw [← interpolate_curve]
  exact interp_nonneg h hx hu

theorem quadratic {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1)
    (ha : 0 ≤ curve c d e f 0 0 x)
    (hb : 0 ≤ curve c d e f (1/2) 0 x)
    (hc : 0 ≤ curve c d e f 1 1 x) :
    0 ≤ curve c d e f z (z^2) x := by
  have hn : 0 ≤ 1-z := sub_nonneg.mpr hz'
  unfold curve excess trial at *
  linear_combination (1-z)^2 * ha + (2*z*(1-z)) * hb + z^2 * hc

end Quad
end FrustratedXXZ
