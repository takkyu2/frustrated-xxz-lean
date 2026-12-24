module

public import XXZ.Sheet.Reflection.Rows

/-! Exact intervals of an open column chain. -/

@[expose] public section
noncomputable section

open Classical Finset Filter Topology
open scoped ComplexConjugate

namespace SquareBand.Bath

open Matrix
open scoped Kronecker

abbrev Mat (α : Type) := Matrix α α ℝ
abbrev Chain (r : Type) (L : ℕ) := Fin L → r

/-- Starting points of complete windows of length k in an open chain. -/
abbrev Starts (L k : ℕ) := Fin (L + 1 - k)

variable {L k : ℕ} {r : Type}

theorem fits (i : Starts L k) : i.val + k ≤ L := by
  have h : i.val < L + 1 - k := i.isLt
  omega

def index (i : Starts L k) (x : Fin k) : Fin L :=
  ⟨i.val + x.val, by have := fits (L := L) (k := k) i; omega⟩

theorem index_injective (i : Starts L k) : Function.Injective (index (L := L) (k := k) i) := by
  intro x y h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

def segment (α : Type) (i : Starts L k) :
    (Fin L → α) ≃ (Fin k → α) × ((Fin i.val → α) × (Fin (L-(i.val+k)) → α)) := by
  let p := i.val
  let t := L-(i.val+k)
  have h : L = p + k + t := by
    have := fits (L := L) (k := k) i
    unfold p t
    omega
  exact ((finCongr h).arrowCongr (Equiv.refl α)).trans
    ((Fin.appendEquiv (p+k) t).symm.trans
      ((Equiv.prodCongr ((Fin.appendEquiv p k).symm.trans (Equiv.prodComm _ _))
        (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)))

theorem segment_center {α : Type} (i : Starts L k) (u : Fin L → α) (x : Fin k) :
    (segment α i u).1 x = u (index i x) := rfl

theorem segment_left {α : Type} (i : Starts L k) (u : Fin L → α) (x : Fin i.val) :
    (segment α (k := k) i u).2.1 x = u ⟨x.val,by have := fits (L := L) (k := k) i; omega⟩ := rfl

theorem segment_right {α : Type} (i : Starts L k) (u : Fin L → α) (x : Fin (L-(i.val+k))) :
    (segment α i u).2.2 x =
      u ⟨i.val+k+x.val,by have := fits (L := L) (k := k) i; omega⟩ := rfl

def split (r : Type) (i : Starts L k) :
    Chain r L ≃ Chain r k × (Chain r i.val × Chain r (L-(i.val+k))) :=
  segment r i

theorem split_center (i : Starts L k) (u : Chain r L) (x : Fin k) :
    (split r i u).1 x = u (index i x) := rfl

def lift [DecidableEq r] (i : Starts L k) (O : Mat (Chain r k)) : Mat (Chain r L) :=
  Matrix.reindex (split r i).symm (split r i).symm (O ⊗ₖ 1)

theorem lift_eq [DecidableEq r] (i : Starts L k) (O : Mat (Chain r k)) :
    Matrix.reindex (split r i) (split r i) (lift i O) = O ⊗ₖ 1 := by
  ext x y
  simp only [lift, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm, Equiv.apply_symm_apply]

def placed [DecidableEq r] (L : ℕ) (O : Mat (Chain r k)) : Mat (Chain r L) :=
  ∑ i : Starts L k, lift i O

end SquareBand.Bath
