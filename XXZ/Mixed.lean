module

public import XXZ.Slots

/-!
# Mixed derivatives of centered insertions in a multilinear form
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Upper


open scoped Matrix.Norms.Operator
open Finset Function

variable {X ι : Type} [Fintype X] [Fintype ι] [DecidableEq ι]

namespace Sections

variable (H : ContinuousMultilinearMap ℂ (fun _ : ι => Op X) ℂ)
  (s : Finset ι) (A : ι → ℂ → Op X) {z : ℂ}

theorem chain (D : ι → Op X) (h : ∀ i ∈ s, HasDerivAt (A i) (D i) z)
    (hn : ∀ i ∉ s, ∀ x, A i x = A i z) :
    HasDerivAt (fun x => H (fun j => A j x))
      (∑ i ∈ s, H (update (fun j => A j z) i (D i))) z := by
  let v := fun i => if i ∈ s then D i else (0 : Op X)
  have hv : HasDerivAt (fun x j => A j x) v z := by
    apply hasDerivAt_pi.mpr
    intro i
    by_cases hi : i ∈ s
    · simpa only [v,hi,ite_true] using! h i hi
    · simp only [v,hi,ite_false,hn i hi]
      exact hasDerivAt_const _ _
  have he := (H.hasFDerivAt _).comp_hasDerivAt z hv
  erw [ContinuousMultilinearMap.linearDeriv_apply] at he
  convert he using 1
  · rfl
  erw [← Finset.sum_subset (subset_univ s) (f := fun i => H (update (fun j => A j z) i (v i)))
    (by intro i _ hi; apply H.map_coord_zero i; simp [v,hi])]
  exact sum_congr rfl fun i hi => by simp [v,hi]

theorem single (i : ι) (m : ι → Op X) {P : ℂ → Op X} {D : Op X} (hp : HasDerivAt P D z) :
    HasDerivAt (fun x => H (update m i (P x))) (H (update m i D)) z := by
  have he := chain H {i} (fun j x => update m i (P x) j) (fun _ => D)
    (z := z) (by intro j hj; obtain rfl := mem_singleton.mp hj; simpa using! hp)
    (by intro j hj x; simp at hj; simp [hj])
  simp only [sum_singleton,update_idem] at he
  exact he

def track (z : ℂ) : ι → Op X := fun i => if i ∈ s then A i z else 1

def cut (i : ι) (x y : ℂ) : ι → Op X := update (track s A y) i (A i x)

def slice (i : ι) (x y : ℂ) := H (cut s A i x y)

variable {s A} {i : ι} {D : ι → Op X}

omit [Fintype ι] in
theorem track_zero (h : ∀ j ∈ s, A j 0 = 1) : track s A 0 = fun _ => 1 := by
  ext j : 1
  unfold track
  split
  · exact h j ‹_›
  · rfl

omit [Fintype ι] in
theorem diagonal (hi : i ∈ s) (x : ℂ) : cut s A i x x = track s A x := by
  exact (congrArg (update (track s A x) i) (show A i x = track s A x i by
    simp [track,hi])).trans (update_eq_self i (track s A x))

theorem sum_dx (hd : ∀ j ∈ s, Differentiable ℂ (A j)) (z : ℂ) :
    deriv (fun x => H (track s A x)) z = ∑ i ∈ s, dx (slice H s A i) z z := by
  have he := chain H s (fun j x => track s A x j) (fun j => deriv (A j) z) (z := z)
    (fun j hj => by simpa only [track,hj,ite_true] using! (hd j hj z).hasDerivAt)
    (fun j hj x => by simp [track,hj])
  rw [he.deriv]
  apply sum_congr rfl
  intro i hi
  exact (single H i (track s A z) (hd i hi z).hasDerivAt).deriv.symm

theorem y_slope (i : ι) (hd : ∀ j ∈ s, HasDerivAt (A j) (D j) 0) (x : ℂ) :
    dy (slice H s A i) x 0 =
      ∑ j ∈ s.erase i, H (update (cut s A i x 0) j (D j)) := by
  have he := chain H (s.erase i) (fun j y => cut s A i x y j) D (z := 0)
    (fun j hj => by
      obtain ⟨hn,hj⟩ := mem_erase.mp hj
      simpa only [cut,update_of_ne hn,track,hj,ite_true] using! hd j hj)
    (fun j hj y => by
      by_cases h : j = i
      · simp [cut,h]
      have hv : j ∉ s := fun he => hj (mem_erase.mpr ⟨h,he⟩)
      simp [cut,h,track,hv])
  exact he.deriv

theorem cross (hi : i ∈ s) (hd : ∀ j ∈ s, HasDerivAt (A j) (D j) 0)
    (h₀ : ∀ j ∈ s, A j 0 = 1) (hu : H (fun _ => 1) = 1) :
    Pair.cross (slice H s A i) 0 =
    ∑ j ∈ s.erase i, (H (update (update (fun _ => 1) i (D i)) j (D j)) -
      H (update (fun _ => 1) i (D i)) * H (update (fun _ => 1) j (D j))) := by
  have ho := track_zero h₀
  have hx : dx (slice H s A i) 0 0 = H (update (fun _ => 1) i (D i)) := by
    have he := (single H i (track s A 0) (hd i hi)).deriv
    rw [ho] at he
    simp only [dx,slice,cut,ho,he]
  have hxy : dx (dy (slice H s A i)) 0 0 =
      ∑ j ∈ s.erase i, H (update (update (fun _ => 1) i (D i)) j (D j)) := by
    unfold dx
    simp_rw [y_slope H i hd]
    apply HasDerivAt.deriv
    apply HasDerivAt.fun_sum
    intro j hj
    have hn := (mem_erase.mp hj).1.symm
    simp_rw [cut,ho,update_comm hn]
    exact single H i _ (hd i hi)
  have hv : slice H s A i 0 0 = 1 := by rw [slice,diagonal hi,ho,hu]
  rw [Pair.cross,hxy,hv,mul_one,hx,y_slope H i hd,diagonal hi,ho,mul_sum,sum_sub_distrib]

end Sections

end XY.Square.Upper
