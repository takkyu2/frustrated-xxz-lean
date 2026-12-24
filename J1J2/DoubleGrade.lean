module

public import J1J2.DoubleMask

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ.Trial.Double

open XY XY.Square XY.Square.RotorBox Matrix Finset

variable {n : ℕ} {ι X : Type} [Fintype X] {e : Fin n ↪ X}
  {A B C : Op X} {u v : Bool}

def Grade (A B : Op X) (u : Bool) : Prop := if u then Anti A B else Commute A B

theorem Grade.symm (h : Grade A B u) : Grade B A u := by
  cases u
  · exact Commute.symm h
  exact Anti.symm h

theorem Grade.both (h : Grade A B u) (k : Grade A C v) :
    Grade A (B*C) (u ^^ v) := by
  cases u <;> cases v
  · exact Commute.mul_right h k
  · exact Anti.right_mul k h
  · exact Anti.mul_right h k
  · exact Anti.both h k

theorem Grade.prod (h : Grade A C u) (k : Grade B C v) :
    Grade (A*B) C (u ^^ v) := (h.symm.both k.symm).symm

theorem grade_xz (x y : X) : Grade (pauliX x) (pauliZ y) (decide (x = y)) := by
  by_cases h : x = y
  · rw [h,decide_eq_true rfl]
    exact (anti_zx y).symm
  rw [decide_eq_false h]
  exact (z_x (Ne.symm h)).symm

def parity (b : Bool) : ℂ := if b then -1 else 1

theorem parity_join (u v : Bool) : parity (u ^^ v) = parity u * parity v := by
  cases u <;> cases v <;> norm_num [parity]

theorem Grade.eq (h : Grade A B u) : A*B = parity u • (B*A) := by
  cases u
  · simpa [parity] using (show A*B = B*A from h)
  simpa [parity] using (show A*B = -(B*A) from h)

structure Code where
  x : ℕ
  z : ℕ
  s : Bool
  deriving DecidableEq

def Code.pushX (w : Code) (i : Fin n) : Code :=
  ⟨w.x ^^^ pin i,w.z,w.s ^^ w.z.testBit i.val⟩

def Code.pushZ (w : Code) (i : Fin n) : Code :=
  ⟨w.x,w.z ^^^ pin i,w.s⟩

structure Stamp (e : Fin n ↪ X) (A : Op X) (w : Code) : Prop where
  digits : Inside n w.x
  left : ∀ x, Grade A (pauliX x) (readBit e w.z x)
  right : ∀ x, Grade A (pauliZ x) (readBit e w.x x)
  vacuum : A *ᵥ emptyWave X = parity w.s • ket (readBit e w.x)

def blank : Code := ⟨0,0,false⟩

theorem initial (e : Fin n ↪ X) : Stamp e 1 blank := by
  constructor
  · intro i _
    simp [blank]
  · intro x
    rw [blank,zero_mask]
    exact Commute.one_left _
  · intro x
    rw [blank,zero_mask]
    exact Commute.one_left _
  rw [one_mulVec,blank,zero_mask]
  simp [parity]
  funext τ
  simp [ket,emptyWave]

end FrustratedXXZ.Trial.Double
