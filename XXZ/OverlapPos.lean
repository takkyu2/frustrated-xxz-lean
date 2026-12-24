module

public import XXZ.WardSum

/-!
# Strict positivity and overlap in a uniform positive source
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Upper


open Matrix Finset

variable {X : Type} [Fintype X] {t K μ h E : ℝ} {L : ℕ} {φ : Wave (Site L)}

theorem field_flip (v : Wave X) (σ : Config X) :
    (XY.transverse X *ᵥ v) σ = ∑ i, v (toggle i σ) := by
  simp only [XY.transverse,Matrix.sum_mulVec,Finset.sum_apply]
  apply sum_congr rfl
  intro i _
  rw [Matrix.add_mulVec,Pi.add_apply,ladder_adj,ladder_apply,ladder_apply]
  cases he : σ i <;> simp [toggle,he]

theorem zero_flip (ht : 0 ≤ t) (hh : 0 < h) (hg : FieldGround t K μ h E L φ)
    {σ : Config (Site L)} (hz : φ σ = 0) (i : Site L) : φ (toggle i σ) = 0 := by
  have he := congrFun (hg.modulus ht hh.le).zero σ
  have hz' : modulus φ σ = 0 := by simp [modulus,hz]
  rw [gapOp,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,Pi.sub_apply,Pi.smul_apply,
    hz',smul_zero,sub_zero,fieldOp,Matrix.sub_mulVec,Matrix.smul_mulVec,Pi.sub_apply,Pi.smul_apply,
    field_flip,hamiltonian_add,Matrix.add_mulVec,Matrix.smul_mulVec,Pi.add_apply,Pi.smul_apply,
    diagonal_zero hz',smul_zero,add_zero,hamiltonian_action,hz'] at he
  simp only [ite_self,mul_zero,sub_zero,← Finset.mul_sum,Pi.zero_apply,smul_eq_mul] at he
  have hn (u : Site L) (b : Bool) :
      0 ≤ (swapWeight L σ (modulus φ) u b).re := by
    unfold swapWeight
    dsimp only
    split <;> simp [modulus]
  have hp := congrArg Complex.re he
  simp only [neg_mul,Complex.neg_re,Complex.re_ofReal_mul,Complex.sub_re,Complex.re_sum,
    Complex.zero_re] at hp
  have hy : ∑ x, (modulus φ (toggle x σ)).re ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ hh
    linarith only [hp,mul_nonneg ht (sum_nonneg (s := univ) fun u _ =>
      sum_nonneg (s := univ) fun b _ => hn u b)]
  have hq (x) : 0 ≤ (modulus φ (toggle x σ)).re := by simp [modulus]
  have hv := (sum_eq_zero_iff_of_nonneg (s := univ) fun x _ => hq x).mp
    (le_antisymm hy (sum_nonneg fun x _ => hq x)) i (mem_univ _)
  simpa [modulus] using hv

theorem everywhere (ht : 0 ≤ t) (hh : 0 < h) (hg : FieldGround t K μ h E L φ)
    (σ : Config (Site L)) : φ σ ≠ 0 := by
  intro hz
  have he (τ : Config (Site L)) (s : Finset (Site L)) :
      φ (s.piecewise τ σ) = 0 := by
    induction s using Finset.induction_on with
    | empty => simpa using hz
    | @insert i s hi ih =>
      by_cases hv : τ i = σ i
      · convert ih using 2
        funext j
        by_cases hj : j = i <;> simp [hj,hi,hv]
      · convert zero_flip ht hh hg ih i using 2
        funext j
        by_cases hj : j = i
        · subst j
          simp [toggle,hi]
          cases hx : σ i <;> cases hy : τ i <;> simp_all
        · simp [toggle,hj]
  have hv (τ : Config (Site L)) : φ τ = 0 := by simpa using he τ univ
  have hu := hg.unit
  simp [mass,hv] at hu

theorem overlap_nonzero (ht : 0 ≤ t) (hh : 0 < h) (hg : FieldGround t K μ h E L φ)
    (v : Wave (Site L)) (hv : mass v = 1) : br (modulus φ) (modulus v) ≠ 0 := by
  obtain ⟨σ,hσ⟩ : ∃ σ, v σ ≠ 0 := by
    by_contra! hn
    simp [mass,hn] at hv
  have he : 0 < ∑ τ, ‖φ τ‖ * ‖v τ‖ := sum_pos' (fun _ _ => by positivity)
    ⟨σ,mem_univ _,mul_pos (norm_pos_iff.mpr (everywhere ht hh hg σ)) (norm_pos_iff.mpr hσ)⟩
  simpa [br,modulus] using (Complex.ofReal_ne_zero.mpr he.ne')

end XY.Square.Upper
