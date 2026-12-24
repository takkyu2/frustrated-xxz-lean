module

public import XXZ.PatchDeriv

/-!
# A uniform coloring of every torus, including odd sides
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator


open Expansion

variable {t K μ a b c : ℝ} {w : Observer} {ω : State} {A B C : Spot} {G : BulkOp}

def Far (s : Finset Cell) {L : ℕ} (i j : Site L) :=
  ∀ x ∈ s, ∀ y ∈ s, shiftMap L i x ≠ shiftMap L j y

theorem Far.restrict {s u : Finset Cell} {L : ℕ} {i j : Site L}
    (h : Far s i j) (hk : u ⊆ s) : Far u i j :=
  fun x hx y hy => h x (hk hx) y (hk hy)

theorem Far.symm {s : Finset Cell} {L : ℕ} {i j : Site L}
    (h : Far s i j) : Far s j i := fun x hx y hy => (h y hy x hx).symm

theorem word_disjoint {L : ℕ} {i j : Site L} {u v : Word Cell}
    (h : Far (sites u ∪ sites v) i j) :
    Commute (atWord u L i) (atWord v L j) := by
  apply separated_words
  rw [disjoint_left]
  intro z hz ht
  obtain ⟨a,ha,hh⟩ := of_sites hz
  obtain ⟨b,hb,he⟩ := of_sites ht
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
  exact h _ (mem_union_left _ (mem_sites hx)) _ (mem_union_right _ (mem_sites hy)) (hh.trans he.symm)

theorem PatchOp.separate (h : PatchOp A) (k : PatchOp B) :
    ∃ s : Finset Cell, ∀ L, ∀ i j : Site L, Far s i j → Commute (A L i) (B L j) := by
  induction h with
  | atom u =>
    induction k with
    | atom v => exact ⟨_,fun _ _ _ he => word_disjoint he⟩
    | plus _ _ ha hb =>
      obtain ⟨s,hs⟩ := ha
      obtain ⟨t,ht⟩ := hb
      exact ⟨s∪t,fun L i j he => (hs L i j (he.restrict subset_union_left)).add_right
        (ht L i j (he.restrict subset_union_right))⟩
    | scale _ z ha =>
      obtain ⟨s,hs⟩ := ha
      exact ⟨s,fun L i j he => (hs L i j he).smul_right z⟩
  | plus _ _ ha hb =>
    obtain ⟨s,hs⟩ := ha
    obtain ⟨t,ht⟩ := hb
    exact ⟨s∪t,fun L i j he => (hs L i j (he.restrict subset_union_left)).add_left
      (ht L i j (he.restrict subset_union_right))⟩
  | scale _ z ha =>
    obtain ⟨s,hs⟩ := ha
    exact ⟨s,fun L i j he => (hs L i j he).smul_left z⟩

def Tint (s : Finset Cell) := Fin (s.card*s.card+1)
instance (s : Finset Cell) : Fintype (Tint s) := inferInstanceAs (Fintype (Fin _))
instance (s : Finset Cell) : Inhabited (Tint s) := ⟨⟨0,Nat.succ_pos _⟩⟩

theorem coloring (s : Finset Cell) (L : ℕ) :
    ∃ c : Site L → Tint s, ∀ i j, c i = c j → i ≠ j → Far s i j := by
  suffices ∀ u : Finset (Site L), ∃ c : Site L → Tint s, ∀ i ∈ u, ∀ j ∈ u,
      c i = c j → i ≠ j → Far s i j by
    simpa using this univ
  intro u
  induction u using Finset.induction_on with
  | empty => exact ⟨fun _ => default,by simp⟩
  | insert i u hi ih =>
    obtain ⟨c,hc⟩ := ih
    let g (p : Cell × Cell) := i + project L p.1 - project L p.2
    let D := (s ×ˢ s).image (c ∘ g)
    have hd : D.card < (univ : Finset (Tint s)).card := by
      apply lt_of_le_of_lt card_image_le
      rw [card_product,card_univ]
      change _ < Fintype.card (Fin _)
      simp
    obtain ⟨a,_,ha⟩ := exists_mem_notMem_of_card_lt_card hd
    have he (j : Site L) (hh : a = c j) : Far s i j := by
      intro x hx y hy hxy
      have hg : g (x,y) = j := sub_eq_iff_eq_add.mpr hxy
      exact ha (mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,by simp [hg,hh]⟩)
    refine ⟨Function.update c i a,?_⟩
    have hn (j) (hj : j ∈ u) : j ≠ i := fun h => hi (h ▸ hj)
    intro x hx' y hy' h hne
    rcases mem_insert.mp hx' with rfl|hx <;> rcases mem_insert.mp hy' with rfl|hy
    · exact (hne rfl).elim
    · exact he y (by simpa [hn _ hy] using h)
    · exact (he x (by simpa [hn _ hx] using h.symm)).symm
    exact hc _ hx _ hy (by simpa [hn _ hx,hn _ hy] using h) hne

end XY.Square.Pulse
