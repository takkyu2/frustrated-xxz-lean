module

public import XXZ.WallAlgebra

/-!
# Row sums and exponential perturbations for a single wall move
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls

open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator symmDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem row_le (A : Mat ι) (i : Index ι) : ∑ j, ‖A i j‖ ≤ ‖A‖ := by
  rw [linfty_opNorm_def]
  simpa using (NNReal.coe_le_coe.mpr (Finset.le_sup
    (f := fun i => ∑ j, ‖A i j‖₊) (mem_univ i)))

theorem op_le (A : Mat ι) (h : ∀ i, ∑ j, ‖A i j‖ ≤ 1) : ‖A‖ ≤ 1 := by
  rw [linfty_opNorm_def,← NNReal.coe_one,NNReal.coe_le_coe,Finset.sup_le_iff]
  simpa [← NNReal.coe_le_coe] using h

theorem create_le (F : Index ι) : ‖create F‖ ≤ 1 := by
  apply op_le
  intro i
  by_cases h : Disjoint i F <;> simp [create,h,apply_ite norm]

theorem flip_le (D : ι → Index ι) (e : ι) : ‖flip D e‖ ≤ 1 := by
  apply op_le
  intro i
  by_cases h : e ∈ i <;> simp [flip,h,apply_ite norm]

theorem small_exp {A : Mat ι} (ha : ‖A‖ ≤ 1/4) : ‖exp A‖ ≤ 4/3 := by
  have hs := hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1/4 by norm_num) (by norm_num)
  rw [show (4:ℝ)/3 = (1-1/4)⁻¹ by norm_num]
  refine (exp_series_hasSum_exp' (𝕂 := ℝ) A).norm_le_of_bounded hs fun n => ?_
  have hn : (1:ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hn)).trans
    ((norm_pow_le A n).trans (pow_le_pow_left₀ (norm_nonneg _) ha n))

theorem small_exp_sub {A B : Mat ι} (ha : ‖A‖ ≤ 1/4) (hb : ‖B‖ ≤ 1/4) (hc : Commute A B) :
    ‖exp A - exp B‖ ≤ 4/3 * ‖A-B‖ := by
  let f (s : ℝ) := exp (B + s • (A-B))
  have hd (s : ℝ) : HasDerivAt f (f s * (A-B)) s := by
    have he (u : ℝ) : f u = exp B * exp (u • (A-B)) :=
      Matrix.exp_add_of_commute _ _ ((hc.symm.sub_right (Commute.refl B)).smul_right u)
    simp only [funext he,mul_assoc]
    exact (hasDerivAt_exp_smul_const (A-B) s).const_mul _
  have hn (s : ℝ) (hs : s ∈ Set.Ico (0:ℝ) 1) : ‖f s * (A-B)‖ ≤ 4/3 * ‖A-B‖ := by
    apply (norm_mul_le _ _).trans
    refine mul_le_mul_of_nonneg_right (small_exp ?_) (norm_nonneg _)
    rw [show B+s • (A-B) = (1-s) • B+s • A by module]
    apply (norm_add_le _ _).trans
    rw [norm_smul,norm_smul,Real.norm_of_nonneg hs.1,Real.norm_of_nonneg (sub_nonneg.mpr hs.2.le)]
    nlinarith [hs.1,hs.2]
  have hh := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s _ => (hd s).hasDerivWithinAt) hn 1 (Set.right_mem_Icc.mpr zero_le_one)
  simpa [f,add_comm B] using hh

def changeBase (A B : Mat ι) := exp A * B * exp (-A)

theorem cancel (A : Mat ι) : exp A * exp (-A) = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_right,add_neg_cancel,exp_zero]

theorem cost {A B : Mat ι} (ha : ‖A‖ ≤ 1/4) (hb : ‖B‖ ≤ 1) :
    ‖changeBase A B‖ ≤ 2 := by
  have hm := small_exp (A := -A) (by rwa [norm_neg])
  refine (norm_mul_le _ _).trans ((mul_le_mul
    ((norm_mul_le _ _).trans (mul_le_mul (small_exp ha) hb (norm_nonneg _) (by norm_num)))
    hm (norm_nonneg _) (by norm_num)).trans ?_)
  norm_num

private theorem split_cost {R : Type} [NormedRing R] (A B C P Q : R) {x : ℝ}
    (ha : ‖P‖ ≤ 4/3) (hb : ‖B‖ ≤ 4/3) (hw : ‖C‖ ≤ 1)
    (hp : ‖A-B‖ ≤ 4/3 * x) (hq : ‖P-Q‖ ≤ 4/3 * x) : ‖A*C*P-B*C*Q‖ ≤ 4*x := by
  have hx : 0 ≤ x := by linarith [norm_nonneg (A-B)]
  rw [show A*C*P-B*C*Q = (A-B)*C*P+B*C*(P-Q) by noncomm_ring]
  have h1 := (norm_mul_le (A-B) C).trans (mul_le_mul hp hw (norm_nonneg _) (by positivity))
  have h2 := (norm_mul_le B C).trans (mul_le_mul hb hw (norm_nonneg _) (by norm_num))
  have h3 := (norm_mul_le ((A-B)*C) P).trans (mul_le_mul h1 ha (norm_nonneg _) (by positivity))
  have h4 := (norm_mul_le (B*C) (P-Q)).trans (mul_le_mul h2 hq (norm_nonneg _) (by norm_num))
  apply (norm_add_le _ _).trans
  linarith

theorem cost_diff {A B C : Mat ι} (ha : ‖A‖ ≤ 1/4) (hb : ‖B‖ ≤ 1/4) (hc : Commute A B)
    (hw : ‖C‖ ≤ 1) : ‖changeBase A C - changeBase B C‖ ≤ 4 * ‖A-B‖ := by
  have hm : ‖-A‖ ≤ 1/4 := by rwa [norm_neg]
  have hn : ‖-B‖ ≤ 1/4 := by rwa [norm_neg]
  have hs := small_exp_sub hm hn hc.neg_left.neg_right
  rw [neg_sub_neg,norm_sub_rev B A] at hs
  exact split_cost _ _ _ _ _ (small_exp hm) (small_exp hb) hw (small_exp_sub ha hb hc) hs

end XY.Square.Walls
