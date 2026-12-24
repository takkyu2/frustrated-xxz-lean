module

public import XXZ.WeightedWard

/-!
# Comparison of transverse susceptibilities against the Ward kernel
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Profile

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {L : ℕ}
variable {t K μ E β h r s : ℝ} {f g u : Site L → ℝ}
variable {φ ψ : Wave (Site L)}


open Upper

theorem corrY_symm {ψ : Wave X} {T : Op X} (ht : Flow ψ T) (i j : X) :
    corrY ψ T i j = corrY ψ T j i := by
  have he := congrArg Complex.re (cov_flip ht (skew i) (skew j))
  simp only [skew_adj,Complex.conj_re,← neg_one_smul ℂ (skew _),cov_smul,
    neg_mul_neg,one_mul] at he
  exact he

theorem cov_X {ψ : Wave X} {T : Op X} (hl : Upper.Law ψ) (hr : Plain ψ)
    (ht : Flow ψ T) (i j : X) :
    |(cov ψ T (pauliX i) (pauliX j)).re| ≤ corrY ψ T i j := by
  let c := fun b d => (cov ψ T (signed i b) (signed j d)).re
  have hp (b d) : 0 ≤ c b d := cov_nonneg hl hr ht i j b d
  have he : (cov ψ T (pauliX i) (pauliX j)).re =
      c false false - c false true - c true false + c true true := by
    simp only [c,signed,Bool.false_eq_true,ite_false,ite_true,pauliX,cov,ev_add,add_mul,mul_add,
      Matrix.smul_mul,Matrix.mul_smul,← neg_one_smul ℂ (ladder _ _),ev_smul,neg_one_mul]
    simp only [Complex.sub_re,Complex.add_re,Complex.neg_re,mul_neg,neg_mul]
    ring
  rw [he,corrY_sum]
  simp only [Fintype.sum_bool]
  change |_| ≤ c true true + c true false + (c false true + c false false)
  rw [abs_le]
  constructor <;> linarith [hp true false,hp false true,hp false false,hp true true]

theorem cov_field {ψ : Wave X} (T : Op X) (u : X → ℝ) :
    (cov ψ T (field u) (field u)).re =
      ∑ i, ∑ j, (u i * u j) * (cov ψ T (pauliX i) (pauliX j)).re := by
  have he : cov ψ T (field u) (field u) =
      ∑ i, ∑ j, cov ψ T ((u i:ℂ) • pauliX i) ((u j:ℂ) • pauliX j) := by
    simp only [cov,field,ev_sum,sum_mul,mul_sum,Finset.sum_sub_distrib]
    exact congrArg₂ (· - ·) sum_comm sum_comm
  rw [he]
  simp only [cov_smul,← Complex.ofReal_mul,Complex.re_sum,Complex.re_ofReal_mul]

theorem bound_field {ψ : Wave X} {T : Op X} {f : X → ℝ} (hl : Upper.Law ψ) (hr : Plain ψ)
    (ht : Flow ψ T) (hh : 0 < h) (hf : ∀ i, h ≤ f i) (u : X → ℝ) :
    h * -(cov ψ T (field u) (field u)).re ≤
    ∑ i, (u i)^2 * (∑ j, f j * corrY ψ T i j) := by
  have two (i j : X) :
      2 * (h * -(u i * u j * (cov ψ T (pauliX i) (pauliX j)).re)) ≤
      (u i)^2 * (f j * corrY ψ T i j) + (u j)^2 * (f i * corrY ψ T j i) := by
    have hp := corrY_nonneg hl hr ht i j
    rw [corrY_symm ht j i]
    calc
      _ ≤ 2*(h*(|u i * u j| * corrY ψ T i j)) := by
        gcongr
        apply (neg_le_abs _).trans
        rw [abs_mul]
        gcongr
        exact cov_X hl hr ht i j
      _ = (2*|u i| * |u j|) * h * corrY ψ T i j := by rw [abs_mul]; ring
      _ ≤ ((u i)^2 + (u j)^2) * h * corrY ψ T i j := by
        gcongr
        nlinarith [sq_nonneg (|u i| - |u j|),sq_abs (u i),sq_abs (u j)]
      _ = (u i)^2 * (h * corrY ψ T i j) + (u j)^2 * (h * corrY ψ T i j) := by ring
      _ ≤ _ := by gcongr <;> exact hf _
  have he := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => two i j
  simp only [sum_add_distrib] at he
  rw [sum_comm (f := fun i j => (u j)^2 * (f i * corrY ψ T j i))] at he
  rw [cov_field]
  simp only [mul_sum,← sum_neg_distrib]
  simp only [← mul_sum, sum_neg_distrib] at he ⊢
  linarith only [he]

end XY.Square.Profile
