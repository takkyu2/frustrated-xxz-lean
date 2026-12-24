module

public import J1J2.FoldPositive

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Fold

open Sector Diag

variable {α β : Type} {P : α → Prop} {Q : β → Prop} {ε : ℝ}

variable {A : α → α → ℤ} {p q : α → α} {s t : ℤ}

def part (A : α → α → ℤ) (p : α → α) (s : ℤ) (i j : α) :=
  A i j + s*A i (p j)

/-- Recover a certificate from the even and odd sectors of a reflection.
The residual bound is retained under averaging. -/
theorem Close.split (p : α → α) (hp : Close P (part A p 1) ε)
    (hm : Close P (part A p (-1)) ε) : Close P A ε := by
  apply Close.avg hp hm
  intro i j
  unfold part
  ring

def Invariant (A : α → α → ℤ) (p : α → α) := ∀ i j, A (p i) j = A i (p j)

structure Character (A : α → α → ℤ) (p : α → α) (s : ℤ) : Prop where
  left : ∀ i j, A (p i) j = s*A i j
  right : ∀ i j, A i (p j) = s*A i j

theorem Invariant.part (h : Invariant A p) (c : Function.Commute p q) (s : ℤ) :
    Invariant (Fold.part A q s) p := by
  intro i j
  simp only [Fold.part,h i j,h i (q j),c j]

theorem Character.part (h : Character A p s) (c : Function.Commute p q) (t : ℤ) :
    Character (Fold.part A q t) p s := by
  constructor
  · intro i j
    rw [Fold.part,Fold.part,h.left,h.left]
    ring
  intro i j
  rw [Fold.part,Fold.part,← c j,h.right,h.right]
  ring

theorem Invariant.character (h : Invariant A p) (hi : Function.Involutive p)
    (hs : s*s = 1) : Character (Fold.part A p s) p s := by
  constructor
  · intro i j
    unfold Fold.part
    rw [h i j,h i (p j),hi j,mul_add,← mul_assoc,hs]
    ring
  intro i j
  unfold Fold.part
  rw [hi j,mul_add,← mul_assoc,hs]
  ring

/-- Relate arbitrary rows to canonical ones. A repeated row with a
negative stabilizer is zero, so it need not be stored at all. -/
structure Related (A : α → α → ℤ) (i j : α) (s : ℤ) : Prop where
  left : ∀ k, A i k = s*A j k
  right : ∀ k, A k i = s*A k j

variable {i j k : α}

theorem Related.refl (A : α → α → ℤ) (i : α) : Related A i i 1 := by
  constructor <;> simp

theorem Character.related (h : Character A p s) (i : α) : Related A (p i) i s :=
  ⟨h.left i,fun j => h.right j i⟩

theorem Related.chain (h : Related A i j s) (g : Related A j k t) :
    Related A i k (s*t) := by
  constructor
  · intro x
    rw [h.left,g.left,mul_assoc]
  intro x
  rw [h.right,g.right,mul_assoc]

theorem Related.zero (h : Related A i i (-1)) (k : α) : Related A i k 0 := by
  constructor
  · intro x
    linarith only [h.left x]
  intro x
  linarith only [h.right x]

end Fold
end FrustratedXXZ
