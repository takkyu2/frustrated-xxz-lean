module

public import XXZ.Pinned

/-!
# Two centered insertions realizing a signed diagonal perturbation
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Upper


open Finset Matrix

variable {X : Type} [Fintype X] [DecidableEq X] {s : Finset X} {i : X} {ψ : Wave X}

omit [DecidableEq X] in
theorem score_comm (hi : i ∉ s) (b : Bool) :
    Diag.op (score s) * ladder i b = ladder i b * Diag.op (score s) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  funext σ
  have he : score s (Function.update σ i (!b)) = score s σ := by
    refine prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]
  rw [← mulVec_mulVec,← mulVec_mulVec,Diag.op,mulVec_diagonal,ladder_apply,ladder_apply]
  simp only [mulVec_diagonal,mul_ite,mul_zero]
  rw [he]

omit [DecidableEq X] in
theorem score_skew (hi : i ∉ s) (hp : Plain ψ) :
    ev ψ (Diag.op (score s) * skew i) = 0 := by
  have hc : Diag.op (score s) * skew i = skew i * Diag.op (score s) := by
    rw [skew_eq,mul_sub,sub_mul,score_comm hi,score_comm hi]
  have ha := ev_adjoint ψ (Diag.op (score s) * skew i)
  have hr := ((diag_fixed (score s)).mul
    ((fixed_signed i false).add (fixed_signed i true))).real hp
  change (ev ψ (Diag.op (score s) * skew i)).im = 0 at hr
  rw [conjTranspose_mul,skew_adj,(diag_hermitian _).eq,neg_mul,← hc,← neg_one_smul ℂ
    (Diag.op (score s) * skew i),ev_smul,Complex.conj_eq_iff_im.mpr hr] at ha
  linear_combination -ha/2

omit [DecidableEq X] in
theorem split_diag (s : Finset X) (i : X) (a e : ℝ) :
    Diag.op (score s) * splitOp i a e = (e:ℂ) • Diag.op (pin s i a) + Diag.op (score s) * skew i := by
  rw [splitOp,mul_add,Matrix.mul_smul]
  congr 2
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  funext σ
  rw [← mulVec_mulVec,Diag.op,Diag.op,mulVec_diagonal,mulVec_diagonal,Matrix.sub_mulVec,
    Matrix.smul_mulVec,Matrix.one_mulVec,Pi.sub_apply,Pi.smul_apply,number_action,pin]
  split <;> simp <;> ring

def sign (b : Bool) : ℝ := if b then 1 else -1

theorem pair_paths (hi : i ∉ s) {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hp : Plain ψ) (he : Diag.mean (pureMoments ψ) (pin s i a) = 0) (b : Bool) :
    let k := 6*s.card+3
    ∃ (A : ℂ → Op X) (D : Op X) (w : ℂ), Curve k (10^k) A D ∧
      SlopeSupport (insert i s) (2*k) D ∧ ‖w‖ ≤ 10^k ∧ ev ψ (A 1) = 0 ∧
      w • A 1 = ((sign b/2:ℝ):ℂ) • (Diag.op (score s) * splitOp i a (sign b)) := by
  have h₀ := (score_path s).weaken (subset_insert i s) le_rfl
  have h₁ := split_path (mem_insert_self i s) ha (show sign b = 1 ∨ sign b = -1 by
    cases b <;> simp [sign])
  obtain ⟨A,D,z,hc,hl,hz,hn,hv⟩ := h₀.mul h₁
  refine ⟨A,D,((sign b/2:ℝ):ℂ) * z,hc,hl,?_,?_,?_⟩
  · rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    refine le_trans (mul_le_of_le_one_left (norm_nonneg _) ?_) hz
    cases b <;> norm_num [sign]
  · have hm := congrArg (ev ψ) hv
    rw [ev_smul,split_diag,ev_add,ev_smul,ev_diag,he,Complex.ofReal_zero,mul_zero,
      score_skew hi hp,add_zero] at hm
    exact (mul_eq_zero.mp hm).resolve_left hn
  · rw [mul_smul,hv]

omit [DecidableEq X] in
theorem pair_sum (s : Finset X) (i : X) (a : ℝ) :
    (∑ b, ((sign b/2:ℝ):ℂ) • (Diag.op (score s) * splitOp i a (sign b))) =
      Diag.op (pin s i a) := by
  rw [Fintype.sum_bool,split_diag,split_diag]
  norm_num [sign]
  module

end XY.Square.Upper
