module

public import XXZ.Oscillator

/-!
# Zero extension of finite tests on disjoint lists of sites or edges
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Instrument


variable {X Y I E : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype E]

def spread (v : X ↪ Y) (u : X → ℝ) (j : Y) :=
  if h : j ∈ Set.range v then u h.choose else 0

omit [Fintype Y] in
@[simp] theorem spread_at (v : X ↪ Y) (u : X → ℝ) (i) : spread v u (v i) = u i := by
  have h : v i ∈ Set.range v := ⟨i,rfl⟩
  rw [spread,dite_eq_left h,v.injective h.choose_spec]

theorem spread_sum {M : Type} [AddCommMonoid M] (v : X ↪ Y) (u : X → ℝ)
    (F : Y → ℝ → M) (h : ∀ i, F i 0 = 0) :
    ∑ i, F i (spread v u i) = ∑ i, F (v i) (u i) := by
  have he : ∑ i ∈ Finset.univ.map v, F i (spread v u i) = ∑ i, F i (spread v u i) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ hi
    have hg : i ∉ Set.range v := by simpa [Set.mem_range] using hi
    rw [spread,dite_eq_right hg,h]
  rw [← he,Finset.sum_map]
  simp

theorem spread_square (v : X ↪ Y) (u : X → ℝ) :
    ∑ i, (spread v u i)^2 = ∑ i, (u i)^2 :=
  spread_sum v u (fun _ r => r^2) (by simp)

theorem mode_spread (v : X ↪ Y) (u : X → ℝ) (P : Y → Op Y) :
    mode P (spread v u) = ∑ i, (u i:ℂ) • P (v i) :=
  spread_sum v u (fun i r => (r:ℂ) • P i) (by simp)

theorem extend_mode (v : X ↪ Y) (u : X → ℝ) (P : X → Op X) (Q : Y → Op Y)
    (he : ∀ i, extendOp v (P i) = Q (v i)) :
    extendOp v (mode P u) = mode Q (spread v u) := by
  rw [mode_spread]
  simp only [mode,extend_sum,extend_smul,he]

def bonds (s : Finset Cell) := {p : s × Bool // p.1.val + step p.2 ∈ s}

noncomputable instance (s : Finset Cell) : Fintype (bonds s) := by unfold bonds; infer_instance

def grid (s : Finset Cell) : Graph s (bonds s) where
  site e := e.val.1
  tip e := ⟨_,e.property⟩
  axis e := e.val.2
  inj := fun _ _ he => Subtype.ext he

theorem grid_lattice (s : Finset Cell) : (grid s).Lattice (inPatch s) := fun _ => rfl

theorem region (i : X ↪ Cell) (j : Y ↪ Cell) (a : Bool) :
    ∃ (s : Finset Cell) (_ : s.Nonempty) (v : X ↪ s) (p : Y ↪ bonds s),
      (grid s).Interior v ∧ (∀ x, (v x).val = i x) ∧
      (∀ y, ((grid s).site (p y)).val = j y) ∧ (∀ y, (grid s).axis (p y) = a) := by
  let s := insert (0:Cell) (Finset.univ.image i ∪
    (Finset.univ.image (fun w : X × Bool => i w.1 + step w.2) ∪
    (Finset.univ.image (fun w : X × Bool => i w.1 - step w.2) ∪
    (Finset.univ.image j ∪ Finset.univ.image (fun y => j y + step a)))))
  have hi (x) : i x ∈ s := Finset.mem_insert_of_mem (Finset.mem_union_left _
    (Finset.mem_image.mpr ⟨x,Finset.mem_univ _,rfl⟩))
  have hc (x b) : i x + step b ∈ s ∧ i x - step b ∈ s := by
    constructor <;> apply Finset.mem_insert_of_mem <;> apply Finset.mem_union_right
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(x,b),Finset.mem_univ _,rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨(x,b),Finset.mem_univ _,rfl⟩))
  have hj (y) : j y ∈ s ∧ j y + step a ∈ s := by
    constructor <;> apply Finset.mem_insert_of_mem <;> apply Finset.mem_union_right <;>
      apply Finset.mem_union_right <;> apply Finset.mem_union_right
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨y,Finset.mem_univ _,rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨y,Finset.mem_univ _,rfl⟩)
  let v : X ↪ s := ⟨fun x => ⟨_,hi x⟩,fun _ _ h => i.injective (congrArg Subtype.val h)⟩
  let p : Y ↪ bonds s := ⟨fun y => ⟨(⟨_,(hj y).1⟩,a),(hj y).2⟩,
    fun _ _ h => j.injective (congrArg (fun e : bonds s => e.val.1.val) h)⟩
  refine ⟨s,Finset.insert_nonempty _ _,v,p,?_,fun _ => rfl,fun _ => rfl,fun _ => rfl⟩
  intro x b
  have hk : (⟨_,(hc x b).2⟩ : s).val + step b ∈ s := by
    change i x - step b + step b ∈ s
    rw [sub_add_cancel]; exact hi x
  exact ⟨⟨⟨(v x,b),(hc x b).1⟩,rfl,rfl⟩,
    ⟨⟨(⟨_,(hc x b).2⟩,b),hk⟩,Subtype.ext (sub_add_cancel (i x) (step b)),rfl⟩⟩

end XY.Square.Instrument
