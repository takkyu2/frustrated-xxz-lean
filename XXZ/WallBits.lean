module

public import XXZ.WallBoard
public import XY.Clustering

/-!
# Occupations, hopping, the even checkerboard and the two-to-one wall map
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls

open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator symmDiff

variable {L : ℕ} {K h t μ b : ℝ} {σ τ : Config (Site L)} {ψ : Wave (Site L)}

def walls (σ : Config (Site L)) : Index (Edge L) :=
  univ.filter fun e => σ e.1 = σ (tip e)

@[simp] theorem mem_walls (e : Edge L) : e ∈ walls σ ↔ σ e.1 = σ (tip e) := by
  simp [walls]

def switch (e : Edge L) (σ : Config (Site L)) := σ ∘ Equiv.swap e.1 (tip e)

theorem switch_at {e : Edge L} (he : e ∉ walls σ) (x : Site L) :
    switch e σ x = if incident e x then !(σ x) else σ x := by
  simp only [mem_walls] at he
  have hne : e.1 ≠ tip e := neighbor_ne _ _ _
  by_cases ha : x = e.1
  · subst x
    simp [incident,switch]
    cases a : σ e.1 <;> cases b : σ (tip e) <;> simp_all
  by_cases hb : x = tip e
  · subst x
    simp [incident,switch]
    cases a : σ e.1 <;> cases b : σ (tip e) <;> simp_all
  simp [incident,switch,ha,hb,Equiv.swap_apply_of_ne_of_ne ha hb]

theorem wall_switch {e : Edge L} (he : e ∉ walls σ) :
    walls (switch e σ) = walls σ ∆ boundary e := by
  ext f
  simp only [mem_symmDiff,mem_walls,boundary,mem_filter,mem_univ,true_and,switch_at he]
  by_cases ha : incident e f.1 <;> by_cases hb : incident e (tip f) <;>
    cases σ f.1 <;> cases σ (tip f) <;> simp [ha,hb]

theorem empty_of_even (hL : Even (L+3)) : ∃ σ : Config (Site L), walls σ = ∅ := by
  let ho := even_iff_two_dvd.mp hL
  refine ⟨fun x => decide (shade ho x = 0),?_⟩
  ext e
  simp only [mem_walls,shade_tip,notMem_empty,iff_false]
  exact (show ∀ x : ZMod 2, decide (x = 0) ≠ decide (x+1 = 0) by decide) _

theorem walls_unique (hw : walls σ = walls τ) (h0 : σ 0 = τ 0) : σ = τ := by
  let f (x : Cell) := σ (project L x) = τ (project L x)
  have hs (a : Bool) (x : Cell) : f (x+step a) = f x := by
    let e : Edge L := (project L x,a)
    have he : σ e.1 = σ (tip e) ↔ τ e.1 = τ (tip e) := by rw [← mem_walls,hw,mem_walls]
    unfold f
    rw [project_add]
    change (σ (tip e) = τ (tip e)) = (σ e.1 = τ e.1)
    revert he
    cases σ e.1 <;> cases τ e.1 <;> cases σ (tip e) <;> cases τ (tip e) <;> simp
  funext i
  have he := constant_of_steps f hs (liftSite L i)
  have hi : project L (liftSite L i) = i := by
    simp [project,liftSite]
  simpa [f,hi,h0] using he

theorem multiplicity (F : Index (Edge L)) :
    (univ.filter fun σ : Config (Site L) => walls σ = F).card ≤ 2 := by
  apply le_trans _ (show Fintype.card Bool ≤ 2 by simp)
  apply Finset.card_le_card_of_injOn (fun σ => σ 0) (fun _ _ => mem_univ _)
  intro σ hs τ ht he
  exact walls_unique ((mem_filter.mp hs).2.trans (mem_filter.mp ht).2.symm) he

end XY.Square.Walls
