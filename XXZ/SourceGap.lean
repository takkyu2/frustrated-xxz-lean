module

public import XXZ.PlaneModel
public import XXZ.SpinLevels

/-!
# A linear spectral gap for the auxiliary field in every grand-canonical box
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

open Finset
variable {X : Type} [Fintype X] {A : Op X}

theorem br_modes (ha : A.IsHermitian) (v w : Wave X) :
    br v w = ∑ i, conj (br (mode ha i) v) * br (mode ha i) w := by
  let U : Op X := ha.eigenvectorUnitary
  have he : U * Uᴴ = 1 := ha.eigenvectorUnitary.property.2
  have hu (i : Config X) (a : Wave X) : (Uᴴ *ᵥ a) i = br (mode ha i) a := by
    simp only [Matrix.mulVec,dotProduct,Matrix.conjTranspose_apply,Complex.star_def,
      U,Matrix.IsHermitian.eigenvectorUnitary_apply,br,mode]
  have hh : br (Uᴴ *ᵥ v) (Uᴴ *ᵥ w) = br v w := by
    rw [br_adj,Matrix.conjTranspose_conjTranspose,Matrix.mulVec_mulVec,he,Matrix.one_mulVec]
  exact hh.symm.trans (sum_congr rfl fun i _ => by rw [hu,hu])

theorem mass_modes (ha : A.IsHermitian) (v : Wave X) :
    mass v = ∑ i, ‖br (mode ha i) v‖^2 := by
  have h := resolve_ev ha (fun _ => 1) v
  simpa only [Complex.ofReal_one,resolve_one,ev_one,Complex.ofReal_re,mul_one] using h

theorem cost_modes (ha : A.IsHermitian) (v : Wave X) :
    (ev v A).re = ∑ i, ‖br (mode ha i) v‖^2 * ha.eigenvalues i := by
  simpa only [resolve_eq] using resolve_ev ha ha.eigenvalues v

variable {t K μ h E : ℝ} {L : ℕ} {ψ : Wave (Site L)}

theorem FieldGround.mode_zero (hg : FieldGround t K μ h E L ψ) :
    ∃ i, (gap_hermitian t K μ h E L).eigenvalues i = 0 := by
  let H := gap_hermitian t K μ h E L
  by_contra! hn
  have hu := hg.unit
  rw [mass_modes H] at hu
  have hh : ∃ i, 0 < ‖br (mode H i) ψ‖^2 := by
    by_contra! he
    have hh := sum_nonpos (s := univ) (fun i _ => he i)
    rw [hu] at hh
    norm_num at hh
  obtain ⟨i,hp⟩ := hh
  have he := cost_modes H ψ
  rw [hg.ev_zero,Complex.zero_re] at he
  exact he.not_lt (sum_pos' (fun j _ => mul_nonneg (sq_nonneg _) (hg.nonneg _))
    ⟨i,mem_univ i,mul_pos hp ((hg.nonneg _).lt_of_ne (hn i).symm)⟩)

theorem FieldGround.gap_mode (hg : FieldGround t K μ h E L ψ) (ht : 0 ≤ t)
    (hk : |K| ≤ 2*t) (hh : 0 ≤ h) :
    ∃ i, (gap_hermitian t K μ h E L).eigenvalues i = 0 ∧
      ∀ j, j ≠ i → 2*h ≤ (gap_hermitian t K μ h E L).eigenvalues j := by
  obtain ⟨i,hi⟩ := hg.mode_zero
  exact ⟨i,hi,fun j hj => by simpa only [hi,add_zero] using Disk.pair_gap hg ht hk hh hj⟩

theorem FieldGround.overlap (hg : FieldGround t K μ h E L ψ)
    (hh : 0 < h) {i : Config (Site L)}
    (hi : ∀ j, j ≠ i → 2*h ≤ (gap_hermitian t K μ h E L).eigenvalues j) (v : Wave (Site L)) :
    ‖br ψ v‖ = ‖br (mode (gap_hermitian t K μ h E L) i) v‖ := by
  let H := gap_hermitian t K μ h E L
  have hz (j) (hj : j ≠ i) : br (mode H j) ψ = 0 := by
    by_contra hn
    have he := cost_modes H ψ
    rw [hg.ev_zero,Complex.zero_re] at he
    exact he.not_lt (sum_pos' (fun k _ => mul_nonneg (sq_nonneg _) (hg.nonneg k))
      ⟨j,mem_univ j,mul_pos (by positivity) (lt_of_lt_of_le (by positivity) (hi j hj))⟩)
  have hu := hg.unit
  rw [mass_modes H,sum_eq_single_of_mem i (mem_univ i) (fun j _ hj => by simp [hz j hj])] at hu
  have hn : ‖br (mode H i) ψ‖ = 1 := by nlinarith [norm_nonneg (br (mode H i) ψ)]
  rw [br_modes H,sum_eq_single_of_mem i (mem_univ i) (fun j _ hj => by simp [hz j hj]),
    norm_mul,RCLike.norm_conj,hn,one_mul]

theorem FieldGround.gap (hg : FieldGround t K μ h E L ψ) (ht : 0 ≤ t)
    (hk : |K| ≤ 2*t) (hh : 0 < h) (v : Wave (Site L)) :
    2*h*(mass v - ‖br ψ v‖^2) ≤ (ev v (gapOp t K μ h E L)).re := by
  let H := gap_hermitian t K μ h E L
  obtain ⟨i,hi,hj⟩ := hg.gap_mode ht hk hh.le
  rw [mass_modes H,cost_modes H,hg.overlap hh hj v,
    ← add_sum_erase _ _ (mem_univ i),add_sub_cancel_left,mul_sum,
    ← add_sum_erase univ (fun j => ‖br (mode H j) v‖^2 * H.eigenvalues j) (mem_univ i)]
  rw [show H.eigenvalues i = 0 from hi,mul_zero,zero_add]
  apply sum_le_sum
  intro j hj'
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (hj j (mem_erase.mp hj').1) (sq_nonneg _)

theorem source_gap (ht : 0 ≤ t) (hk : |K| ≤ 2*t) (μ : ℝ) (hh : 0 < h) (L : ℕ) :
    SourceGap t K μ h (2*h) L := by
  obtain ⟨E,ψ,hg⟩ := exists_field t K μ h L
  refine ⟨E,ψ,hg.unit,?_,?_⟩
  · have e := hg.zero
    rw [gapOp,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,sub_eq_zero] at e
    exact e
  intro v
  have he := hg.gap ht hk hh v
  rw [gapOp,ev_sub,ev_smul,ev_one,Complex.sub_re,← Complex.ofReal_mul,Complex.ofReal_re] at he
  exact he

end XY.Square
