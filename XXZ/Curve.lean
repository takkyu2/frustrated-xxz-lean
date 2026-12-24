module

public import XXZ.Mixed

/-!
# Polynomial insertion paths for the multidimensional correlation estimate
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Upper


open scoped Matrix.Norms.Operator
open Finset Function Sections

variable {X ι : Type} [Fintype X] [DecidableEq ι] {ψ : Wave X} {T : Op X}
  {τ : ι → ℕ} {p q : ℕ} {s : Finset ι} {U : (ι → Op X) → Op X}

structure Curve (k : ℕ) (B : ℝ) (A : ℂ → Op X) (D : Op X) : Prop where
  line : Line k A
  real : ∀ r : ℝ, Fixed (A r)
  zero : A 0 = 1
  diff : Differentiable ℂ A
  slope : HasDerivAt A D 0
  small : Small (A (point 1)) B

theorem Schedule.good (h : Schedule T τ p q s U) (ht : Flow ψ T) {V : ι → Op X}
    (ha : ∀ i ∈ s, Good (V i)) : Good (U V) := by
  induction h with
  | wait p n => exact (ht.pow n).good
  | slot i => exact ha _ (mem_singleton_self _)
  | join _ _ _ ih ik =>
    exact (ih (fun i hi => ha i (mem_union_left _ hi))).mul
      (ik (fun i hi => ha i (mem_union_right _ hi)))

namespace Schedule

variable [Fintype ι] {k : ℕ} {B : ℝ} {A : ι → ℂ → Op X} {D : ι → Op X}
  (h : Schedule T τ p q univ U) (ht : Flow ψ T) (hc : ∀ i, Curve k B (A i) (D i))

include h hc

theorem left_deg (s : Finset ι) (i : ι) (y : ℂ) :
    Entries k (fun x => U (cut s A i x y)) := by
  let d := fun j => if j = i then k else 0
  have he : ∑ j, d j = k := by simp [d]
  refine (h.entries (A := fun j x => cut s A i x y j) d ?_).mono he.le
  intro j _
  by_cases hj : j = i
  · subst j
    simpa [cut,d] using (hc i).line.entries
  · simp only [cut,update_of_ne hj]
    exact Entries.const _ _

theorem right_deg (s : Finset ι) (i : ι) (x : ℂ) :
    Entries (∑ _j : ι, k) (fun y => U (cut s A i x y)) := by
  apply h.entries (A := fun j y => cut s A i x y j)
  intro j _
  by_cases hj : j = i
  · subst j
    simp only [cut,update_self]
    exact Entries.const _ _
  · simp only [cut,update_of_ne hj,track]
    by_cases hs : j ∈ s
    · simpa only [hs,ite_true] using (hc j).line.entries
    · simp only [hs,ite_false]
      exact Entries.const _ _

include ht

theorem admissible (s : Finset ι) (i : ι) {x y : ℂ} (hx : 0 ≤ x.im) (hy : 0 ≤ y.im) :
    Good (U (cut s A i x y)) := by
  apply h.good ht
  intro j _
  by_cases hj : j = i
  · simpa only [cut,hj,update_self] using (hc i).line.good x hx
  · simp only [cut,update_of_ne hj,track]
    split
    · exact (hc j).line.good y hy
    · exact good_one

theorem pairs (hp : Law ψ) (hr : Plain ψ) {i : ι} (hi : i ∈ s) :
    Pair k (∑ _j : ι, k) (Sections.slice (h.map ψ) s A i) := by
  have hz : ev ψ (U (cut s A i 0 0)) = 1 := by
    rw [diagonal hi,track_zero (fun j _ => (hc j).zero),h.idle_ev ht hp.unit]
  refine ⟨fun y => (h.left_deg hc s i y).ev ψ,fun x => (h.right_deg hc s i x).ev ψ,
    hp.two (M := fun x y => U (cut s A i x y))
      (fun y hy => ⟨h.left_deg hc s i y,fun _ hx => h.admissible ht hc s i hx hy⟩)
      (fun x hx => ⟨h.right_deg hc s i x,fun _ hy => h.admissible ht hc s i hx hy⟩)
      (hz.trans_ne one_ne_zero),?_,hz⟩
  intro a b
  change (ev ψ (U (cut s A i a b))).im = 0
  apply Fixed.real _ hr
  apply h.fixed ht
  intro j _
  by_cases hj : j = i
  · simpa only [cut,hj,update_self] using (hc i).real a
  · simp only [cut,update_of_ne hj,track]
    split
    · exact (hc j).real _
    · exact fixed_one

theorem diagonal_line (s : Finset ι) :
    Line (∑ _j : ι, k) (fun z => U (track s A z)) := by
  apply h.lines (A := fun j z => track s A z j) ht
  intro j _
  by_cases hj : j ∈ s
  · simpa only [track,hj,ite_true] using (hc j).line
  · simp only [track,hj,ite_false]
    exact (Line.const good_one).mono (Nat.zero_le _)

theorem top_le (s : Finset ι) (hb : 0 ≤ B) (hu : mass ψ = 1) :
    ‖h.map ψ (track s A (point 1))‖ ≤ B^s.card := by
  let d := fun i => if i ∈ s then B else 1
  have he : ∏ i, d i = B^s.card := by simp [d]
  have hv : Small (U (track s A (point 1))) (∏ i, d i) := by
    apply h.small ht
    intro i _
    by_cases hi : i ∈ s
    · simpa only [hi,track,d,ite_true] using (hc i).small
    · simp only [hi,track,d,ite_false]
      exact Small.one
  rw [he] at hv
  exact (hv.ev_le hu).trans_eq (abs_of_nonneg (pow_nonneg hb _))

end Schedule

end XY.Square.Upper
