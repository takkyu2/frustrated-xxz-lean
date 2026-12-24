module

public import J1J2.DiagonalBand

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Strip

variable {ω : State} {c d e f K g X Z t a : ℝ}

/-- Bundle of local correlation inequalities in the sublattice-gauged frame, including the two rotated tests. -/
structure Local (c d e f : ℝ) : Prop where
  low : 1.5202*c+0.373*d-0.41846*e+0.03598*f ≤ 0.20274
  high : 1.5202*c+0.373*d-0.41846*e+0.05222*f ≤ 0.20333
  axial : 2*c+d ≤ 1143/3200
  axial' : 2*c-d ≤ 1/4
  diag : 2*e-f ≤ 1143/3200
  diag' : 2*e+f ≤ 1/4
  trans : 2*c-1/4 ≤ e
  vert : 2*d-1/4 ≤ f
  f_lower : -1/4 ≤ f

/-- Conservative lower bound for the variational trial state with amplitudes (60/61, 11/61). -/
def trial (K g : ℝ) :=
  0.269296 + 0.042900*K - g*(0.226644 + 0.007362*K)

def surplus (K g c d e f : ℝ) := 2*c+K*d-g*(2*e+K*f)-trial K g

theorem trial_pos (hk : 0 ≤ K) (hg : 0 ≤ g)
    (hw : Minimizer (1/2) K g ω) : 0 ≤ surplus K g (cNN ω) (dNN ω) (cDiag ω) (dDiag ω) := by
  have he := Trial.local_lower hw (by norm_num : (0:ℝ) ≤ 60/61)
    (by norm_num : (60/61:ℝ)^2+(11/61)^2 = 1)
  unfold Trial.value at he
  unfold surplus trial
  linarith only [he,hk,hg,mul_nonneg hk hg]

def threshold (K : ℝ) := 0.14-K/2
def initial (Z : ℝ) : ℝ := if Z = 0 then 0.9 else 1.296
def mult (Z x : ℝ) := initial Z + 0.101*x + 0.313*x^2

/-- Infrared budget for the positive Fourier modes for either sign of f + K e;
setting Z = 0 accounts for truncating a negative slope. -/
def budget (K g c d e f Z t : ℝ) :=
  (1-2*g)*(4*0.51*(c-1/5000)-0.489*0.51^2) -
    (0.489*(c+K*d-g*(e+K*f)) + Z*(d+K*c) + t*g*(f+K*e))

def Pay (K g c d e f Z t : ℝ) :=
  budget K g c d e f Z t - mult Z (K/0.28)*surplus K g c d e f

/-- Base term and power coefficients of budget(0.28 x, s(1 − x)) as a quadratic in x,
prior to subtracting the degree-two trial multiplier. -/
def base (c : ℝ) := 4*0.51*(c-1/5000)-0.489*0.51^2

def a0 (c d e f Z t s : ℝ) :=
  (1-2*s)*base c - 0.489*(c-s*e) - Z*d - t*s*f
def a1 (c d e f Z t s : ℝ) :=
  2*s*base c - 0.489*(0.28*d+s*e-0.28*s*f) - 0.28*Z*c - t*s*(0.28*e-f)
def a2 (e f t s : ℝ) := -0.489*0.28*s*f + 0.28*t*s*e

def r0 (c e s : ℝ) := 2*c-2*s*e-0.269296+s*0.226644
def r1 (d e f s : ℝ) := 0.28*d+2*s*e-0.28*s*f-0.28*0.042900+s*(0.28*0.007362-0.226644)
def r2 (f s : ℝ) := 0.28*s*(f-0.007362)

def quartic (x p q r u v : ℝ) := p+q*x+r*x^2+u*x^3+v*x^4
def Controls (p q r u v : ℝ) : Prop :=
  0 ≤ p ∧ 0 ≤ 4*p+q ∧ 0 ≤ 6*p+3*q+r ∧ 0 ≤ 4*p+3*q+2*r+u ∧ 0 ≤ p+q+r+u+v

theorem positive {x p q r u v : ℝ} (h : Controls p q r u v) (hx : 0 ≤ x) (hu : x ≤ 1) :
    0 ≤ quartic x p q r u v := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := h
  have hn : 0 ≤ 1-x := by linarith
  unfold quartic
  linear_combination (1-x)^4*h0 + (x*(1-x)^3)*h1 + (x^2*(1-x)^2)*h2 +
    (x^3*(1-x))*h3 + x^4*h4

def Check (c d e f Z t s : ℝ) :=
  Controls (a0 c d e f Z t s - initial Z*r0 c e s)
    (a1 c d e f Z t s - initial Z*r1 d e f s - 0.101*r0 c e s)
    (a2 e f t s - initial Z*r2 f s - 0.101*r1 d e f s - 0.313*r0 c e s)
    (-0.101*r2 f s - 0.313*r1 d e f s) (-0.313*r2 f s)

set_option maxHeartbeats 1200000 in
theorem Check.valid {s : ℝ} (h : Check c d e f Z t s) (hk : 0 ≤ K) (hu : K ≤ 0.28) :
    0 ≤ Pay K (s*(1-K/0.28)) c d e f Z t := by
  have hh := positive h (show 0 ≤ K/0.28 by positivity) ((div_le_one (by norm_num)).mpr hu)
  apply hh.trans_eq
  unfold quartic a0 a1 a2 base r0 r1 r2 Pay mult surplus budget trial
  ring

end Strip
end FrustratedXXZ
