module

public import XXZ.Gamma
public import XXZ.DelayModel
public import XXZ.Thermal

/-!
# The physical transverse correlation and the number commutator
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Upper

open Matrix Finset

variable {X : Type} [Fintype X] {ψ : Wave X} {T : Op X}

omit [Fintype X] in
theorem skew_eq (i : X) : skew i = ladder i false - ladder i true := by
  simp [skew,signed,sub_eq_add_neg]

theorem skew_adj (i : X) : (skew i)ᴴ = -skew i := by
  simp [skew_eq,ladder_adj,sub_eq_add_neg]

theorem skew_ev (hr : Plain ψ) (i : X) : ev ψ (skew i) = 0 := by
  have he := ev_adjoint ψ (skew i)
  have hu := ((fixed_signed i false).add (fixed_signed i true)).real hr
  change (ev ψ (skew i)).im = 0 at hu
  rw [skew_adj,← neg_one_smul ℂ (skew i),ev_smul,Complex.conj_eq_iff_im.mpr hu] at he
  linear_combination -he / 2

theorem skew_mass (i : X) (ψ : Wave X) : mass (skew i *ᵥ ψ) = mass ψ := by
  have he : (skew i)ᴴ * skew i = 1 := by
    rw [skew_adj,neg_mul,skew_eq,sub_mul,mul_sub,mul_sub,ladder_nilpotent,ladder_nilpotent,
      zero_sub,sub_zero,neg_sub,sub_neg_eq_add,add_comm]
    exact anti_commute _
  have hh := ev_square ψ (skew i)
  rw [he,ev_one] at hh
  exact_mod_cast hh.symm

theorem W_corr (hr : Plain ψ) (ht : Fixed T) (i j : X) :
    ev ψ (W i * T * W j) = (corrY ψ T i j : ℂ) := by
  have hv (x : X) : Fixed (skew x) := (fixed_signed x false).add (fixed_signed x true)
  have he (x : X) : W x = Complex.I • skew x := by rw [W,skew_eq]
  rw [he,he,Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.I_mul_I,
    ev_smul,neg_one_mul,corrY,cov,skew_ev hr,zero_mul,zero_sub]
  symm
  apply Complex.ext
  · rfl
  · rw [Complex.ofReal_im,Complex.neg_im,(((hv i).mul ht).mul (hv j)).real hr,neg_zero]

theorem skew_corr (hr : Plain ψ) (T : Op X) (i j : X) :
    corrY ψ T i j = (br (skew i *ᵥ ψ) (T *ᵥ (skew j *ᵥ ψ))).re := by
  rw [corrY,cov,skew_ev hr,zero_mul,zero_sub,br_adj,skew_adj,neg_mulVec,
    ← neg_one_smul ℂ (_ *ᵥ _),br_smul,neg_one_mul,mulVec_mulVec,mulVec_mulVec,br_ev]

theorem number_h : (numOp X).IsHermitian := by
  simp [IsHermitian,numOp,conjTranspose_sum,hop_adj]

theorem comm_skew (i : X) :
    numOp X * skew i - skew i * numOp X = -(ladder i false + ladder i true) := by
  have hf := comm_num_ladder i false
  have ht := comm_num_ladder i true
  simp at hf ht
  rw [skew_eq]
  linear_combination (norm := noncomm_ring) hf - ht

theorem comm_bias (X : Type) [Fintype X] :
    numOp X * XY.transverse X - XY.transverse X * numOp X = -(∑ i, skew i) := by
  simp only [XY.transverse,Matrix.mul_sum,Matrix.sum_mul,← Finset.sum_sub_distrib,
    ← Finset.sum_neg_distrib,ladder_adj,Bool.not_false]
  apply sum_congr rfl
  intro i _
  have hf := comm_num_ladder i false
  have ht := comm_num_ladder i true
  simp at hf ht
  rw [skew_eq]
  linear_combination (norm := noncomm_ring) hf + ht

theorem number_pair (ψ : Wave X) (i : X) :
    2 * (br (skew i *ᵥ ψ) (numOp X *ᵥ ψ)).re = -(2 * (ev ψ (ladder i false)).re) := by
  have he := congrArg (fun A : Op X => (ev ψ A).re) (comm_skew i)
  simp only [ev_sub,Complex.sub_re,← neg_one_smul ℂ (ladder i false + (ladder i false)ᴴ),ev_smul,
    ev_add,show ladder i true = (ladder i false)ᴴ from (ladder_adj i false).symm,ev_adjoint,
    Complex.conj_re,neg_one_mul,Complex.neg_re,Complex.add_re] at he
  have hh := congrArg Complex.re (ev_adjoint ψ (numOp X * skew i))
  rw [conjTranspose_mul,skew_adj,number_h.eq,neg_mul,← neg_one_smul ℂ (skew i * numOp X),
    ev_smul,neg_one_mul,Complex.neg_re,Complex.conj_re] at hh
  rw [br_mul,skew_adj,neg_mul,← neg_one_smul ℂ (skew i * numOp X),ev_smul,
    neg_one_mul,Complex.neg_re]
  linarith only [hh,he]

variable {t K μ h E : ℝ} {L : ℕ} {φ : Wave (Site L)}

theorem in_field : InField t K μ h E L φ ↔ FieldGround t K μ h E L φ := by
  have he (v : Wave (Site L)) :
      (ev v (gapOp t K μ h E L)).re = (ev v (sourceH t K μ h L)).re - E*mass v := by
    rw [gapOp,ev_sub,ev_smul,ev_one,Complex.sub_re,← Complex.ofReal_mul,Complex.ofReal_re]
    rfl
  have hz : gapOp t K μ h E L *ᵥ φ = sourceH t K μ h L *ᵥ φ - (E:ℂ) • φ := by
    rw [gapOp,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]
    rfl
  exact ⟨fun a => ⟨a.1,hz.trans (sub_eq_zero.mpr a.2.1),fun v =>
    by rw [he]; exact sub_nonneg.mpr (a.2.2 v)⟩,
    fun a => ⟨a.unit,sub_eq_zero.mp (hz.symm.trans a.zero),fun v =>
      by have hv := a.lower v; rw [he] at hv; exact sub_nonneg.mp hv⟩⟩

theorem number_source (hg : FieldGround t K μ h E L φ) :
    gapOp t K μ h E L *ᵥ (numOp (Site L) *ᵥ φ) =
    (-(h:ℂ)) • ∑ i, skew i *ᵥ φ := by
  let H := gapOp t K μ h E L
  let N := numOp (Site L)
  have hc : H * N - N * H = (-(h:ℂ)) • ∑ i : Site L, skew i := by
    unfold H N gapOp fieldOp
    have he := (Square.comm_num t K μ L).eq
    rw [sub_mul,mul_sub,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,
      Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,he]
    linear_combination (norm := module) (h:ℂ) • comm_bias (Site L)
  have hh := congrArg (fun A : Op (Site L) => A *ᵥ φ) hc
  simp only [Matrix.sub_mulVec,← mulVec_mulVec,show H *ᵥ φ = 0 from hg.zero,mulVec_zero,sub_zero,
    Matrix.smul_mulVec,Matrix.sum_mulVec] at hh
  exact hh

end XY.Square.Upper
