module

public import XXZ.Hard

/-!
# Replicating an arbitrary quantum state on disjoint blocks of a lattice
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Blocks
open Finset

variable {B X Y : Type}

def select (b : B) (w : Word (B × X)) : Word X :=
  w.filterMap fun z => if z.1.1 = b then some (z.1.2,z.2) else none

def used (w : Word (B × X)) : Finset B := (w.map fun z => z.1.1).toFinset

theorem select_unused (b : B) (w : Word (B × X)) (hb : b ∉ used w) :
    select b w = [] := by
  induction w with
  | nil => rfl
  | cons z w ih =>
    rw [show used (z::w) = insert z.1.1 (used w) by simp [used],mem_insert,not_or] at hb
    have he := ih hb.2
    rw [select,List.filterMap_cons,ite_eq_right (Ne.symm hb.1)]
    exact he

variable [Fintype X]

def copies (ψ : Wave X) : Table (B × X) :=
  fun w => ∏ b ∈ used w, pureMoments ψ (select b w)

def tensor [Fintype B] (ψ : Wave X) : Wave (B × X) :=
  fun σ => ∏ b, ψ (fun i => σ (b,i))

theorem factor_action [Fintype B] (ψ : Wave X) (w : Word (B × X)) (σ : Config (B × X)) :
    (wordOp w *ᵥ tensor ψ) σ =
      ∏ b, (wordOp (select b w) *ᵥ ψ) (fun i => σ (b,i)) := by
  induction w generalizing σ with
  | nil => simp [select,tensor]
  | cons z w ih =>
    obtain ⟨⟨b,x⟩,c⟩ := z
    rw [wordOp_cons,← Matrix.mulVec_mulVec,ladder_action_dec,ih]
    rw [← mul_prod_erase _ (fun k =>
      (wordOp (select k (((b,x),c)::w)) *ᵥ ψ) (fun i => σ (k,i))) (mem_univ b)]
    have he : select b (((b,x),c)::w) = (x,c)::select b w := by simp [select]
    rw [he,wordOp_cons,← Matrix.mulVec_mulVec,ladder_action_dec]
    by_cases h : σ (b,x) = c
    · simp only [h,ite_true]
      rw [← mul_prod_erase _ _ (mem_univ b)]
      have hk : (fun i => Function.update σ (b,x) (!c) (b,i)) =
          Function.update (fun i => σ (b,i)) x (!c) := by
        funext i; simp [Function.update_apply]
      rw [hk]
      congr 1
      refine prod_congr rfl fun k hk => ?_
      have hn := (mem_erase.mp hk).1
      simp [select,hn,hn.symm]
    simp [h]

theorem factor [Fintype B] (ψ : Wave X) (w : Word (B × X)) :
    pureMoments (tensor ψ) w = ∏ b, pureMoments ψ (select b w) := by
  let e : Config (B × X) ≃ (B → Config X) := Equiv.curry _ _ _
  rw [pureMoments,ev,← Equiv.sum_comp e.symm]
  simp only [factor_action,tensor,map_prod,← prod_mul_distrib]
  exact (Fintype.prod_sum (fun b (τ : Config X) =>
    conj (ψ τ) * (wordOp (select b w) *ᵥ ψ) τ)).symm

theorem tensor_unit [Fintype B] {ψ : Wave X} (h : mass ψ = 1) :
    mass (tensor (B := B) ψ) = 1 := by
  have he := factor ψ ([] : Word (B × X))
  simpa [pureMoments,select,ev_one,h] using he

theorem valid {ψ : Wave X} (h : mass ψ = 1) : Valid (copies (B := B) ψ) := by
  intro Y _ f
  let F := univ.image (fun i => (f i).1)
  let g : Y ↪ (F × X) := ⟨fun i => (⟨(f i).1,mem_image_of_mem _ (mem_univ i)⟩,(f i).2),by
    intro i j he
    apply f.injective
    exact congrArg (fun z : F × X => (z.1.val,z.2)) he⟩
  have he : (fun w => copies ψ (relabel f w)) = fun w => pureMoments (tensor ψ) (relabel g w) := by
    funext w
    rw [copies,factor]
    have hs : used (relabel f w) ⊆ F := by
      intro b hb
      simp [used,relabel] at hb
      obtain ⟨i,_,_,rfl⟩ := hb
      exact mem_image_of_mem _ (mem_univ i)
    rw [prod_subset hs (fun b _ hb => by simp [select_unused _ _ hb,pureMoments,ev_one,h])]
    rw [← Finset.prod_attach]
    refine prod_congr (by simp) fun b _ => ?_
    congr 1
    simp only [select,relabel,List.filterMap_map]
    apply List.filterMap_congr
    intro z _
    have hj : (g z.1).1 = b ↔ (f z.1).1 = b.val := Subtype.ext_iff
    simp only [Function.comp_apply]
    split <;> split <;> first | rfl | tauto
  rw [he]
  exact pure_restrict g _ (tensor_unit h)

theorem relabel_index (ψ : Wave X) (p : Equiv.Perm B) (w : Word (B × X)) :
    copies ψ (relabel (fun z : B × X => (p z.1,z.2)) w) = copies ψ w := by
  have he : used (relabel (fun z : B × X => (p z.1,z.2)) w) = (used w).image p := by
    ext b
    simp [used,relabel]
  rw [copies,copies,he,prod_image p.injective.injOn]
  refine prod_congr rfl fun b _ => ?_
  congr 1
  simp [select,relabel,List.filterMap_map]

end Blocks
end XY.Square
