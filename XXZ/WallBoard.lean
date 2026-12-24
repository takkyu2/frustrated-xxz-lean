module

public import XXZ.WallGap
public import XY.TrialEstimate
public import XY.Kubo

/-!
# A regular edge system on the square torus
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls

open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator symmDiff

variable {L : ℕ} {K h t μ b : ℝ} {σ τ : Config (Site L)} {ψ : Wave (Site L)}

def incident (e : Edge L) (x : Site L) := x = e.1 ∨ x = tip e

def boundary (e : Edge L) : Index (Edge L) :=
  univ.filter fun f => ¬(incident e f.1 ↔ incident e (tip f))

def starAt (x : Site L) : Index (Edge L) :=
  (univ.image fun d => (x,d)) ∪ (univ.image fun d => (x - project L (step d),d))

theorem star_bound (x : Site L) : (starAt x).card ≤ 4 := by
  refine (card_union_le _ _).trans ((Nat.add_le_add card_image_le card_image_le).trans ?_)
  simp

theorem star_mem {e : Edge L} {x : Site L} (h : incident e x) : e ∈ starAt x := by
  rcases h with rfl|rfl
  · exact mem_union_left _ (mem_image.mpr ⟨e.2,mem_univ _,rfl⟩)
  · exact mem_union_right _ (mem_image.mpr ⟨e.2,mem_univ _,by simp [tip]⟩)

theorem eight (f : Edge L) : (univ.filter fun e => f ∈ reach boundary e).card ≤ 8 := by
  have hs : (univ.filter fun e => f ∈ reach boundary e) ⊆ starAt f.1 ∪ starAt (tip f) := by
    intro e he
    apply mem_union.mpr
    have hh : incident e f.1 ∨ incident e (tip f) := by
      rcases mem_insert.mp (mem_filter.mp he).2 with rfl|hz
      · exact Or.inl (Or.inl rfl)
      have := (mem_filter.mp hz).2
      tauto
    exact hh.imp star_mem star_mem
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add (star_bound _) (star_bound _)))

theorem board_action {p : Equiv.Perm (Site L)} {q : Equiv.Perm Bool}
    (hp : PreservesSteps p q) : Action boundary (p.prodCongr q) := by
  intro e
  let r := p.prodCongr q
  have hf (f : Edge L) : (r f).1 = p f.1 := rfl
  have ht (f : Edge L) : tip (r f) = p (tip f) := (hp _ _).symm
  have hi (x : Site L) : incident (r e) (p x) ↔ incident e x := by simp [incident,hf,ht]
  ext f
  obtain ⟨g,rfl⟩ := r.surjective f
  change r g ∈ Finset.map r.toEmbedding (boundary e) ↔ r g ∈ boundary (r e)
  rw [show r g ∈ Finset.map r.toEmbedding (boundary e) ↔ g ∈ boundary e from mem_map' _]
  simp only [boundary,mem_filter,hf,ht,hi,mem_univ]

theorem regular (L : ℕ) : Regular (boundary (L := L)) := by
  refine ⟨eight,?_⟩
  rintro ⟨x,a⟩ ⟨y,b⟩
  by_cases h : a = b
  · subst b
    exact ⟨_,board_action (translation_steps L (y-x)),Prod.ext (sub_add_cancel y x) rfl⟩
  have hq : flipAxes a = b := by cases a <;> cases b <;> simp_all [flipAxes]
  let z := y - exchangeAxes L x
  have he : PreservesSteps ((exchangeAxes L).trans (Equiv.addLeft z)) flipAxes := by
    intro u k
    change z + exchangeAxes L (u+_) = z + exchangeAxes L u + _
    rw [square_steps L u k,add_assoc]
  exact ⟨_,board_action he,Prod.ext (sub_add_cancel y (exchangeAxes L x)) hq⟩

end XY.Square.Walls
