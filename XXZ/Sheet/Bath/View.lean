module

public import XXZ.Sheet.Bath.Segment

/-!
# Coordinate views of a matrix

A local insertion is specified by the entries it reads and the equality
of all spectator coordinates. Composition keeps both spectator tests.
-/

@[expose] public section
noncomputable section

open Classical Finset Filter Topology
open scoped ComplexConjugate

namespace SquareBand.Bath

open Matrix
open scoped Kronecker

/-- An observable reads selected coordinates, leaving the other coordinates unchanged. -/
structure View (X A : Type) where
  read : X → A
  same : X → X → Prop

namespace View

variable {X Y A B : Type}

def op (s : View X A) (M : Mat A) : Mat X :=
  Matrix.of fun x y => if s.same x y then M (s.read x) (s.read y) else 0

theorem op_apply (s : View X A) (M : Mat A) (x y : X) :
    s.op M x y = if s.same x y then M (s.read x) (s.read y) else 0 := rfl

def comp (s : View X Y) (t : View Y A) : View X A where
  read x := t.read (s.read x)
  same x y := s.same x y ∧ t.same (s.read x) (s.read y)

theorem op_comp (s : View X Y) (t : View Y A) (M : Mat A) :
    (s.comp t).op M = s.op (t.op M) := by
  ext x y
  simp only [op_apply, comp]
  split_ifs <;> tauto

def first (A B : Type) : View (A × B) A := ⟨Prod.fst, fun x y => x.2 = y.2⟩

def last (A B : Type) : View (A × B) B := ⟨Prod.snd, fun x y => x.1 = y.1⟩

theorem first_op [DecidableEq B] (M : Mat A) :
    (first A B).op M = M ⊗ₖ (1 : Mat B) := by
  ext x y
  simp [op_apply, first, Matrix.kroneckerMap_apply, Matrix.one_apply]

theorem last_op [DecidableEq A] (M : Mat B) :
    (last A B).op M = (1 : Mat A) ⊗ₖ M := by
  ext x y
  simp [op_apply, last, Matrix.kroneckerMap_apply, Matrix.one_apply]

def side (A : Type) (b : Bool) : View (A × A) A := if b then last A A else first A A

def point {ι : Type} (A : Type) (i : ι) : View (ι → A) A where
  read x := x i
  same x y := ∀ j, j ≠ i → x j = y j

def each (ι : Type) (s : View X A) : View (ι → X) (ι → A) where
  read x i := s.read (x i)
  same x y := ∀ i, s.same (x i) (y i)

def interval {L k : ℕ} (A : Type) (i : Starts L k) : View (Fin L → A) (Fin k → A) where
  read x t := x (index i t)
  same x y := ∀ j ∉ Set.range (index i), x j = y j

theorem interval_same {L k : ℕ} (i : Starts L k) (x y : Fin L → A) :
    (interval A i).same x y ↔ (segment A i x).2 = (segment A i y).2 := by
  rw [Prod.ext_iff, funext_iff, funext_iff]
  simp only [segment_left, segment_right, interval]
  constructor
  · intro h
    constructor <;> intro j <;> apply h <;> rintro ⟨t,ht⟩ <;>
      have := congrArg Fin.val ht <;> simp only [index] at this <;> omega
  · rintro ⟨hl,hr⟩ j hj
    by_cases h : j.val < i.val
    · exact hl ⟨j.val,h⟩
    have h' : i.val+k ≤ j.val := by
      by_contra! hn
      apply hj
      exact ⟨⟨j.val-i.val,by omega⟩,Fin.ext (by simp [index]; omega)⟩
    have he := hr ⟨j.val-(i.val+k),by omega⟩
    simp only at he
    convert he using 2 <;> exact Fin.ext (by simp; omega)

theorem lift_op {r : Type} [DecidableEq r] {L k : ℕ} (i : Starts L k) (M : Mat (Chain r k)) :
    lift i M = (interval r i).op M := by
  ext x y
  rw [lift, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, op_apply, interval_same]
  simp only [split, Equiv.symm_symm]
  have h (p : Prop) (d e : Decidable p) (c : ℝ) :
      c * @ite ℝ p d 1 0 = @ite ℝ p e c 0 := by
    have he : d = e := Subsingleton.elim _ _
    subst e
    split <;> simp
  exact h _ _ _ (M ((interval r i).read x) ((interval r i).read y))

end View

end SquareBand.Bath
