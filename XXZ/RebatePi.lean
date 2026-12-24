module

public import XXZ.RebatePay

/-!
# Exact coefficients from two and three steps of the Wallis recursion
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Momentum

open Finset Matrix Instrument Pulse.Axis

variable {L n j : ℕ} {t K r s a b A B C D J x y z : ℝ}
  {m : ℤ} {ψ : Wave (Site L)} {q : Bool} {p : Site L} {ω : State}

open Real

def coeff₁ : ℝ := 9/4*(wallis 1^2/2)-27/16*(wallis 2^2/2)
def coeff₂ : ℝ := 9/4*(wallis 2^2/2)-27/16*(wallis 3^2/2)

theorem weight₁_limit : Tendsto weight₁ atTop (𝓝 coeff₁) :=
  ((below_limit 0).const_mul _).sub ((below_limit 1).const_mul _)

theorem weight₂_limit : Tendsto weight₂ atTop (𝓝 coeff₂) :=
  ((below_limit 1).const_mul _).sub ((below_limit 2).const_mul _)

theorem coefficients : 0.245 ≤ coeff₁ ∧ 0 ≤ coeff₂ ∧ coeff₂ ≤ 0.1293 := by
  have hp : 9.86960 < π^2 := by nlinarith only [pi_gt_d20]
  have hu : π^2 < 9.86961 := by nlinarith only [pi_lt_d20,pi_pos]
  rw [coeff₁,coeff₂,wallis_recur 0,wallis_recur 1,wallis_zero,wallis_one]
  norm_num
  constructor
  · field_simp
    linarith only [hu]
  constructor <;> field_simp <;> linarith only [hu,hp]

end XY.Square.Momentum
