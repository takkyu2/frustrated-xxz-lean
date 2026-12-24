module

public import XXZ.TangentStep

/-!
# Passing from norm estimates to quadratic form estimates on the full space
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {A B : Op X} {a b : ℝ} {d e : ℕ}


def val (ψ : Wave X) (A : Op X) := (ev ψ A).re

theorem val_add (ψ : Wave X) (A B : Op X) : val ψ (A+B) = val ψ A + val ψ B := by
  simp [val,ev_add]

theorem val_sub (ψ : Wave X) (A B : Op X) : val ψ (A-B) = val ψ A - val ψ B := by
  simp [val,ev_sub]

theorem val_scale (ψ : Wave X) (s : ℝ) (A : Op X) : val ψ (s • A) = s * val ψ A := by
  rw [val,← Complex.coe_smul,ev_smul,Complex.re_ofReal_mul]; rfl

theorem val_one (ψ : Wave X) : val ψ 1 = mass ψ := by simp [val,ev_one]

theorem val_square (ψ : Wave X) (A : Op X) : val ψ (Aᴴ * A) = mass (A *ᵥ ψ) := by
  simp [val,ev_square]

theorem val_post (ψ : Wave X) (A B : Op X) :
    val ψ (Aᴴ * B * A) = val (A *ᵥ ψ) B := by rw [val,← ev_post]; rfl

theorem val_norm (ψ : Wave X) (A : Op X) : val ψ A ≤ ‖A‖ * mass ψ := by
  let u : EuclideanSpace ℂ (Config X) := WithLp.toLp 2 ψ
  have h : ev ψ A = inner ℂ u (toEuclideanCLM (𝕜 := ℂ) (n := Config X) A u) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
    rfl
  rw [val,h]
  refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  apply (mul_le_mul_of_nonneg_left ((toEuclideanCLM (𝕜 := ℂ) (n := Config X) A).le_opNorm u) (norm_nonneg u)).trans
  rw [l2_opNorm_toEuclideanCLM,mul_left_comm,← sq,EuclideanSpace.norm_sq_eq]
  exact le_rfl

theorem mass_bound (ψ : Wave X) (A : Op X) :
    mass (A *ᵥ ψ) ≤ ‖A‖ ^ 2 * mass ψ := by
  rw [← val_square,sq,← l2_opNorm_conjTranspose_mul_self]
  exact val_norm _ _

theorem norm_by_mass (ha : 0 ≤ a)
    (h : ∀ ψ, mass (A *ᵥ ψ) ≤ a^2 * mass ψ) : ‖A‖ ≤ a := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ ha fun v => ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq]
  exact h v.ofLp

theorem First.estimate {ι : Type} [TopologicalSpace ι]
    {F : ι → ℝ → Op X} {G : ι → Op X}
    (h : First F G) {S : Set ι} (hs : IsCompact S) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i ∈ S, ∀ ψ, val ψ (F i 0) + t * val ψ (G i) - ε*t*mass ψ ≤
      val ψ (F i t) := by
  filter_upwards [h.approx hs he] with t ht i hi ψ
  have hh := val_norm ψ (-(F i t - F i 0 - t • G i))
  rw [norm_neg,neg_sub,sub_sub_eq_add_sub,val_sub,val_add,val_scale] at hh
  linarith [hh.trans (mul_le_mul_of_nonneg_right (ht i hi) (mass_nonneg ψ))]

end XY.Square.Pulse
