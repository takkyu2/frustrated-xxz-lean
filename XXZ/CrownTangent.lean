module

public import XXZ.CrownCool

/-!
# Exponential concentration of every supporting density on the half interval
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Crown

open Finset

variable {t K h β a c C ρ : ℝ} {L R : ℕ}

variable {N : ℕ} {b : ℝ} (e : Estimate t K a c C R N b)
include e

theorem Estimate.slope {s : ℝ} (hb : b ≤ β) (hp : 0 < β)
    (hh : |h+s| ≤ a) (ht : HeatTangent t K (2*K+h) β ρ) :
    s*(ρ-1/2) ≤ C * Real.exp (-(β*c)) := by
  have hc := Heat.heat_half t K hp (2*K+h)
  have hs := ht (2*K+(h+s))
  have hf := e.hot hb hp hh
  unfold deviation at hf
  linarith

theorem Estimate.tangent (hb : b ≤ β) (hp : 0 < β)
    (ht : HeatTangent t K (2*K+h) β ρ) (hh : |h| < a) :
    (a-|h|)*|ρ-1/2| ≤ C * Real.exp (-(β*c)) := by
  have hs (s : ℝ) (hu : |s| = a-|h|) :=
    e.slope hb hp ((abs_add_le h s).trans (by rw [hu]; linarith)) ht
  have ha : 0 < a-|h| := sub_pos.mpr hh
  rcases le_total 0 (ρ-1/2) with h₁|h₁
  · rw [abs_of_nonneg h₁]
    exact hs _ (abs_of_pos ha)
  rw [abs_of_nonpos h₁,mul_neg,← neg_mul]
  exact hs _ ((abs_neg _).trans (abs_of_pos ha))

theorem Estimate.band (hb : b ≤ β) (hp : 0 < β)
    (ht : HeatTangent t K (2*K+h) β ρ) (hh : |h| ≤ a/2) :
    |ρ-1/2| ≤ (2*C/a)*Real.exp (-(β*c)) := by
  have ha := e.radius
  rw [div_mul_eq_mul_div,le_div_iff₀ ha]
  linarith [e.tangent hb hp ht (show |h| < a by linarith),
    mul_le_mul_of_nonneg_right hh (abs_nonneg (ρ-1/2))]

end XY.Square.Crown
