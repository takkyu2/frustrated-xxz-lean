module

public import XXZ.Skew

/-!
# Spectral Ward identity for the source ground vector
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Upper


open Matrix Finset

variable {X : Type} [Fintype X] {A : Op X}

theorem resolved_br (ha : A.IsHermitian) (v w : Wave X) (f : Config X → ℂ) :
    br v (resolve ha f *ᵥ w) =
      ∑ j, conj (br (mode ha j) v) * br (mode ha j) w * f j := by
  let U : Op X := ha.eigenvectorUnitary
  have hv (i : Config X) (u : Wave X) : (Uᴴ *ᵥ u) i = br (mode ha i) u := by
    simp only [Matrix.mulVec,dotProduct,Matrix.conjTranspose_apply,Complex.star_def,
      U,IsHermitian.eigenvectorUnitary_apply,br,mode]
  change br v ((U * diagonal f * Uᴴ) *ᵥ w) = _
  rw [← mulVec_mulVec,← mulVec_mulVec,← conjTranspose_conjTranspose U,← br_adj]
  rw [conjTranspose_conjTranspose U]
  unfold br
  apply sum_congr rfl
  intro i _
  rw [mulVec_diagonal,hv,hv]
  unfold br
  ring

variable {t K μ h E : ℝ} {L : ℕ} {φ ψ : Wave (Site L)}

theorem same_source (ht : 0 ≤ t) (hk : |K| ≤ 2*t) (hh : 0 < h)
    (hg : FieldGround t K μ h E L φ) (hp : FieldGround t K μ h E L ψ) (B : Op (Site L)) :
    ev φ B = ev ψ B := by
  obtain ⟨i,_,hi⟩ := hg.gap_mode ht hk hh.le
  let H := gap_hermitian t K μ h E L
  have hn : ∀ j, j ≠ i → 0 < H.eigenvalues j :=
    fun j hj => lt_of_lt_of_le (by positivity) (hi j hj)
  obtain ⟨c,hc,rfl⟩ := unique_mode H hg.unit hg.zero hn
  obtain ⟨d,hd,rfl⟩ := unique_mode H hp.unit hp.zero hn
  rw [ev_scale,ev_scale,hc,hd]

theorem row_br (hg : FieldGround t K μ h E L φ) (hr : Plain φ) (i : Site L) (s : ℝ) :
    h * ∑ j, corrY φ (kernel (gapOp t K μ h E L) s) i j =
    -(br (skew i *ᵥ φ) (kernel (gapOp t K μ h E L) s *ᵥ
      (gapOp t K μ h E L *ᵥ (numOp (Site L) *ᵥ φ)))).re := by
  rw [number_source hg,Matrix.mulVec_smul,br_smul,neg_mul,Complex.neg_re,neg_neg,
    Complex.re_ofReal_mul,Matrix.mulVec_sum,br_sum,Complex.re_sum]
  simp_rw [skew_corr hr]

theorem ward_spectrum (ht : 0 ≤ t) (hk : |K| ≤ 2*t) (hh : 0 < h)
    (hg : FieldGround t K μ h E L φ) (hr : Plain φ) (i : Site L) :
    ∃ c d : Config (Site L) → ℝ, (∀ j, 0 < d j) ∧
      (∑ j, c j) = (ev φ (ladder i false)).re ∧
      ∀ s : ℝ, h * ∑ j, corrY φ (kernel (gapOp t K μ h E L) s) i j =
        ∑ j, c j * d j * Real.exp (-s * d j) := by
  let H := gap_hermitian t K μ h E L
  let v := skew i *ᵥ φ
  let w := numOp (Site L) *ᵥ φ
  let c := fun j => -(conj (br (mode H j) v) * br (mode H j) w).re
  obtain ⟨r,hz,hp⟩ := hg.gap_mode ht hk hh.le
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
  · have hx := number_pair φ i
    rw [br_modes H,Complex.re_sum] at hx
    unfold c v w
    rw [sum_neg_distrib]
    linarith only [hx]
  · intro s
    rw [row_br hg hr,mulVec_mulVec,kernel,← Complex.ofReal_neg,resolve_exp H]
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

end XY.Square.Upper
