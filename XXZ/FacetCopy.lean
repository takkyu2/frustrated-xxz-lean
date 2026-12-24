module

public import XXZ.FacetReverse

/-!
# Copying a family of block observables by reflection
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Facet

open Finset Matrix NormedSpace Mirror
open scoped Matrix.Norms.Operator

variable {t K h β a c C ρ : ℝ} {L R : ℕ}

variable {X I : Type} [Fintype X] [Fintype I] {d : Cut X I} {A B F G : Op X} {P Q : Op I}

namespace Face

variable {Y Z : Type} (q : Face Y)

def pair (q : Face Y) : (q.Half × Bool) ≃ Y where
  toFun a := if a.2 then q.rev a.1.val else a.1.val
  invFun i := (q.pick i,decide (¬q.left i))
  left_inv a := by
    rcases a with ⟨i,_|_⟩
    · simp [i.property,show q.pick i.val = i from Subtype.ext (q.pick_left i.property)]
    simp [i.property,swap,pick_rev,show q.pick i.val = i from Subtype.ext (q.pick_left i.property)]
  right_inv i := by
    by_cases h : q.left i
    · simp [h,q.pick_left h]
    simp [h,q.pick_right h,q.inv i]

def clone (q : Face Y) (b : Bool) (a : Y → Z) (i : Y) := a (q.pair (q.pick i,b))

theorem clone_at (b c : Bool) (a : Y → Z) (i : q.Half) :
    q.clone b a (q.pair (i,c)) = a (q.pair (i,b)) := by
  have h : q.pick (q.pair (i,c)) = i :=
    congrArg Prod.fst (q.pair.symm_apply_apply (i,c))
  rw [clone,h]

theorem clone_left (a : Y → Z) {i : Y} (hi : q.left i) :
    q.clone false a i = a i := by simp [clone,pair,q.pick_left hi]

theorem clone_flip (a : Y → Z) {i : Y} (hi : ¬q.left i) :
    q.clone false a i = a (q.rev i) := by simp [clone,pair,q.pick_right hi]

theorem prod_pairs [Fintype Y] (f : Y → ℝ) :
    ∏ i, f i = (∏ i : q.Half, f i.val) * ∏ i : q.Half, f (q.rev i.val) := by
  rw [← Equiv.prod_comp q.pair,Fintype.prod_prod_type]
  simp only [Fintype.prod_bool,pair,Equiv.coe_fn_mk,ite_true,Bool.false_eq_true,ite_false,
    prod_mul_distrib]
  ring

end Face

end XY.Square.Facet
