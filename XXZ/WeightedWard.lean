module

public import XXZ.ProfileGap

/-!
# Weighted Ward identity for the inhomogeneous transverse field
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

theorem comm_field (u : X → ℝ) :
    numOp X * field u - field u * numOp X = ∑ i, (-(u i:ℂ)) • skew i := by
  simp only [field,Matrix.mul_sum,Matrix.sum_mul,← Finset.sum_sub_distrib,
    Matrix.smul_mul,Matrix.mul_smul,← smul_sub,neg_smul,← smul_neg]
  apply sum_congr rfl
  intro i _
  congr 1
  have hf := comm_num_ladder i false
  have ht := comm_num_ladder i true
  simp at hf ht
  rw [skew_eq,pauliX]
  linear_combination (norm := noncomm_ring) hf + ht

theorem Base.number (hg : Base t K μ f E φ) :
    gap t K μ f E *ᵥ (numOp (Site L) *ᵥ φ) =
    ∑ i, (-(f i:ℂ)) • (skew i *ᵥ φ) := by
  let H := gap t K μ f E
  let N := numOp (Site L)
  have hc : H * N - N * H = ∑ i, (-(f i:ℂ)) • skew i := by
    unfold H N gap tilted
    have he := (Square.comm_num t K μ L).eq
    rw [sub_mul,mul_sub,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,he]
    linear_combination (norm := module) comm_field f
  have hh := congrArg (fun A : Op (Site L) => A *ᵥ φ) hc
  simp only [Matrix.sub_mulVec,← mulVec_mulVec,show H *ᵥ φ = 0 from hg.zero,mulVec_zero,sub_zero,
    Matrix.smul_mulVec,Matrix.sum_mulVec] at hh
  exact hh

theorem Base.row (hg : Base t K μ f E φ) (hr : Plain φ) (i : Site L) (s : ℝ) :
    ∑ j, f j * corrY φ (kernel (gap t K μ f E) s) i j =
    -(br (skew i *ᵥ φ) (kernel (gap t K μ f E) s *ᵥ
      (gap t K μ f E *ᵥ (numOp (Site L) *ᵥ φ)))).re := by
  simp only [hg.number,Matrix.mulVec_sum,br_sum,Complex.re_sum,← sum_neg_distrib,
    Matrix.mulVec_smul,br_smul,neg_mul,Complex.neg_re,neg_neg,Complex.re_ofReal_mul,skew_corr hr]

theorem Base.ward (ht : 0 ≤ t) (hk : |K| ≤ 2*t) (hh : 0 < h)
    (hf : ∀ i, h ≤ f i) (hg : Base t K μ f E φ) (hr : Plain φ) (i : Site L) :
    ∃ c d : Config (Site L) → ℝ, (∀ j, 0 < d j) ∧
      (∑ j, c j) = (ev φ (ladder i false)).re ∧
      ∀ s : ℝ, ∑ j, f j * corrY φ (kernel (gap t K μ f E) s) i j =
        ∑ j, c j * d j * Real.exp (-s * d j) := by
  let H := gap_h t K μ f E
  let v := skew i *ᵥ φ
  let w := numOp (Site L) *ᵥ φ
  let c := fun j => -(conj (br (mode H j) v) * br (mode H j) w).re
  obtain ⟨r,hz,hp⟩ := hg.gap_mode ht hk hh.le hf
  have h₀ : br (mode H r) v = 0 := by
    apply norm_eq_zero.mp
    unfold v
    rw [← hg.overlap hh hp,br_ev,skew_ev hr,norm_zero]
  refine ⟨c,fun j => if j = r then 1 else H.eigenvalues j,?_,?_,?_⟩
  · intro j
    dsimp only
    split
    · exact one_pos
    · exact lt_of_lt_of_le (by positivity) (hp _ ‹_›)
  · have hx := Upper.number_pair φ i
    rw [br_modes H,Complex.re_sum] at hx
    unfold c v w
    rw [sum_neg_distrib]
    linarith only [hx]
  · intro s
    rw [hg.row hr,mulVec_mulVec,kernel,← Complex.ofReal_neg,resolve_exp H]
    conv_lhs => arg 1; arg 1; arg 2; arg 1; rhs; rw [← resolve_eq H]
    rw [resolve_mul,resolved_br,Complex.re_sum,← sum_neg_distrib]
    apply sum_congr rfl
    intro j _
    change -(conj (br (mode H j) v) * br (mode H j) w * _).re = _
    by_cases hj : j = r
    · simp [c,hj,h₀]
    simp only [c,ite_eq_right hj,← Complex.ofReal_mul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      mul_zero,sub_zero]
    ring

end XY.Square.Profile
