module

public import XXZ.TopNorm

/-!
# The Hermitian part bounds growth throughout the right half-plane
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ray

open Metric

open Disk Upper NormedSpace
open scoped Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {A B : Op X}

open Matrix

theorem log_bound_base (A : Op X) :
    ‖exp A‖^2 ≤ ‖exp (Aᴴ+A)‖ := by
  have ht := ((lie_product Aᴴ A).norm).comp
    (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℕ) < 2 by decide))
  apply ge_of_tendsto ht
  filter_upwards with n
  let m := (2:ℕ)^n
  let T := exp (dt m • A)
  have hh : exp A = T^m := by
    unfold T
    rw [← Matrix.exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
    simp [dt,m]
  have he : exp (dt m • Aᴴ) = Tᴴ := by
    rw [show dt m • Aᴴ = (dt m • A)ᴴ by rw [conjTranspose_smul,star_trivial],
      exp_conjTranspose]
  change ‖exp A‖^2 ≤ ‖(exp (dt m • Aᴴ) * T)^m‖
  rw [he,hh,norm_dyadic (isHermitian_conjTranspose_mul_self _),
    l2_opNorm_conjTranspose_mul_self, mul_pow,sq]
  exact mul_self_le_mul_self (norm_nonneg _) (norm_pow_le T m)

theorem log_bound {C : ℝ} (ha : A.IsHermitian) (h : ∀ v, mass v = 1 → (ev v A).re ≤ C)
    (he : Bᴴ+B = (2:ℂ) • A) : Real.log ‖exp B‖ ≤ C := by
  have hh := log_bound_base B
  have hb := exp_norm ha h (show (0:ℝ) ≤ 2 by norm_num)
  rw [he] at hh
  rw [Complex.ofReal_ofNat,two_mul,Real.exp_add,← sq] at hb
  apply (Real.log_le_iff_le_exp (norm_pos_iff.mpr (Matrix.isUnit_exp _).ne_zero)).mpr
  exact le_of_sq_le_sq (hh.trans hb) (Real.exp_pos _).le

theorem stationary {D : ℂ → Op X} {c : ℝ → ℝ}
    (hd : DifferentiableOn ℂ D right)
    (hg : ∀ z ∈ right, Good (exp (D z)))
    (ha : ∀ x : ℝ, 0 < x → (D x).IsHermitian)
    (he : ∀ z ∈ right, (D z)ᴴ + D z = (2:ℂ) • D z.re)
    (hc : ∀ x : ℝ, 0 < x → (∀ v, mass v = 1 → (ev v (D x)).re ≤ c x) ∧
      ∃ v, mass v = 1 ∧ (ev v (D x)).re = c x)
    {a : ℝ} (hpos : 0 ≤ a) (b : ℝ) :
    Envelope (fun x => a * c x + b) := by
  have h : Period (fun z => exp (D z)) := by
    refine ⟨?_,hg,?_⟩
    · have hh : Differentiable ℂ (exp : Op X → Op X) :=
        fun z => (exp_analytic _).differentiableAt
      exact hh.comp_differentiableOn hd
    intro x hx
    rw [IsHermitian,← exp_conjTranspose,ha x hx]
  have hl (x : ℝ) (hx : 0 < x) : Real.log ‖exp (D x)‖ = c x :=
    exp_log_norm (ha _ hx) (hc _ hx).1 (hc _ hx).2
  obtain ⟨F,hf,hu,hr⟩ := h.shield hpos b
  refine ⟨F,hf,?_,fun x hx => (hr x hx).trans (by simp only [hl x hx])⟩
  intro z hz
  have hle := log_bound (ha _ hz) (hc _ hz).1 (he _ hz)
  exact (hu z hz).trans (Real.exp_le_exp.mpr
    (add_le_add_left (mul_le_mul_of_nonneg_left hle hpos) _))

end XY.Square.Ray
