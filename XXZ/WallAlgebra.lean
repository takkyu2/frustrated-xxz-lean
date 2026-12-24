module

public import Mathlib

/-!
# Creation on sets of walls and a local involutive move
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls

open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator symmDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev Index (ι : Type) := Finset ι
abbrev Mat (ι : Type) := Matrix (Index ι) (Index ι) ℂ
abbrev Coeff (ι : Type) := Index ι → ℂ

def create (F : Index ι) : Mat ι :=
  Matrix.of fun A B => if Disjoint A F ∧ A ∪ F = B then 1 else 0

def flip (D : ι → Index ι) (e : ι) : Mat ι :=
  Matrix.of fun A B => if e ∉ A ∧ A ∆ D e = B then 1 else 0

def size (ι : Type) [Fintype ι] [DecidableEq ι] : Mat ι :=
  diagonal fun A => (A.card : ℂ)

theorem cr_mul (F A B : Index ι) (M : Mat ι) :
    (create F * M) A B = if Disjoint A F then M (A ∪ F) B else 0 := by
  by_cases h : Disjoint A F <;> simp [Matrix.mul_apply,create,h]

theorem fl_mul (D : ι → Index ι) (e : ι) (A B : Index ι) (M : Mat ι) :
    (flip D e * M) A B = if e ∉ A then M (A ∆ D e) B else 0 := by
  by_cases h : e ∈ A <;> simp [Matrix.mul_apply,flip,h]

theorem cr_comm (F G : Index ι) : Commute (create F) (create G) := by
  apply Matrix.ext
  intro A B
  rw [cr_mul,cr_mul]
  simp only [create,of_apply,disjoint_union_left,union_assoc,ite_and]
  simp only [union_comm G F,disjoint_comm (a := G) (b := F)]
  split_ifs <;> rfl

def reach (D : ι → Index ι) (e : ι) := insert e (D e)

theorem cr_fl (D : ι → Index ι) (e : ι) {F : Index ι} (hf : Disjoint F (reach D e)) :
    Commute (create F) (flip D e) := by
  obtain ⟨he,hd⟩ := Finset.disjoint_insert_right.mp hf
  apply Matrix.ext
  intro A B
  rw [cr_mul,fl_mul]
  have hd' : Disjoint (A ∆ D e) F ↔ Disjoint A F := by
    simp only [Finset.disjoint_left,Finset.mem_symmDiff]
    grind [Finset.disjoint_left]
  have hs : (A ∪ F) ∆ D e = (A ∆ D e) ∪ F := by
    ext
    simp only [mem_union,mem_symmDiff]
    grind [Finset.disjoint_left]
  simp only [flip,create,of_apply,mem_union,he,or_false,hd',hs,ite_and]
  split_ifs <;> rfl

theorem cr_size (F : Index ι) :
    create F * size ι - size ι * create F = (F.card : ℂ) • create F := by
  ext A B
  simp only [size,mul_diagonal,diagonal_mul,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,create,of_apply]
  split_ifs with h
  · rw [← h.2,card_union_of_disjoint h.1]
    push_cast
    ring
  · simp

end XY.Square.Walls
