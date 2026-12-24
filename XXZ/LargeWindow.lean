module

public import XXZ.FarField

/-!
# Cardinality control of a window average from the cofinite limit
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Instrument


open Gram
variable {k : Cell → ℝ} {w : ℝ}

theorem large_window (hl : Tendsto k cofinite (𝓝 w)) {a : ℝ} (ha : w < a) :
    ∃ N : ℕ, ∀ F : Finset Cell, N ≤ F.card → Gram.square k F < a := by
  obtain ⟨b,hb,hba⟩ := exists_between ha
  let bad := {x | ¬ k x < b}
  have hbad : bad.Finite := eventually_cofinite.mp (hl.eventually (gt_mem_nhds hb))
  let B := hbad.toFinset
  let r x := max (k x-b) 0
  let R := ∑ x ∈ B, r x
  have hc (F : Finset Cell) (i : F) : ∑ j : F, k (j.val - i.val) ≤ F.card * b + R := by
    let p (j : F) := j.val - i.val
    have hp : Function.Injective p := fun _ _ he => Subtype.ext (sub_left_inj.mp he)
    have hr : ∑ j : F, r (p j) ≤ R := by
      rw [← Finset.sum_image hp.injOn]
      refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.univ.image p ∪ B)
        Finset.subset_union_left (fun x _ _ => le_max_right _ _)).trans_eq ?_
      symm
      refine Finset.sum_subset Finset.subset_union_right ?_
      intro x _ hx
      have hh : k x < b := by simpa [B,bad] using hx
      exact max_eq_right (sub_nonpos.mpr hh.le)
    have hu : (∑ j : F, k (j.val - i.val)) ≤ ∑ j : F, (b + r (p j)) := by
      apply Finset.sum_le_sum
      intro j _
      exact (sub_le_iff_le_add'.mp (le_max_left _ _))
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul] at hu
    exact hu.trans (add_le_add le_rfl hr)
  obtain ⟨N,hN⟩ := exists_nat_gt (R/(a-b))
  refine ⟨N+1,fun F hF => ?_⟩
  have hp : 0 < (F.card:ℝ) := by exact_mod_cast (show 0 < F.card by omega)
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => hc F i)
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_coe,nsmul_eq_mul] at hh
  have hq : R < F.card * (a-b) := (div_lt_iff₀ (sub_pos.mpr hba)).mp
    (hN.trans_le (by exact_mod_cast (show N ≤ F.card by omega)))
  apply (div_lt_iff₀ (by positivity : 0 < (F.card:ℝ)^2)).mpr
  exact hh.trans_lt (by nlinarith [mul_lt_mul_of_pos_left hq hp])

end XY.Square.Instrument
