module

public import J1J2.DoubleGrade

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ.Trial.Double

open XY XY.Square XY.Square.RotorBox Matrix Finset

variable {n : ℕ} {ι X : Type} [Fintype X] {e : Fin n ↪ X}
  {A B C : Op X} {u v : Bool}

variable {w : Code}

omit [Fintype X] in
theorem pin_read (e : Fin n ↪ X) (a : ℕ) (i : Fin n) (x : X) :
    readBit e (a ^^^ pin i) x = (readBit e a x ^^ decide (e i = x)) := by
  rw [toggle_bit,toggle]
  by_cases h : e i = x
  · subst x
    simp
  simp [h,Function.update_of_ne (Ne.symm h)]

theorem Stamp.pushX (h : Stamp e A w) (i : Fin n) :
    Stamp e (A * pauliX (e i)) (w.pushX i) := by
  constructor
  · exact inside_pin h.digits i
  · intro x
    have ht : Grade (pauliX (e i)) (pauliX x) false := x_x _ _
    simpa [Code.pushX] using (h.left x).prod ht
  · intro x
    rw [Code.pushX,pin_read]
    exact (h.right x).prod (grade_xz _ _)
  rw [(h.left (e i)).eq,hit,smul_mulVec,← mulVec_mulVec,h.vacuum,
    mulVec_smul,x_ket,Code.pushX,toggle_bit,parity_join,smul_smul,mul_comm]

theorem Stamp.pushZ (h : Stamp e A w) (i : Fin n) :
    Stamp e (A * pauliZ (e i)) (w.pushZ i) := by
  constructor
  · exact h.digits
  · intro x
    rw [Code.pushZ,pin_read,show (e i = x) = (x = e i) from propext eq_comm]
    exact (h.left x).prod (grade_xz _ _).symm
  · intro x
    have ht : Grade (pauliZ (e i)) (pauliZ x) false := z_z _ _
    simpa [Code.pushZ] using (h.right x).prod ht
  rw [← mulVec_mulVec,empty_z]
  exact h.vacuum

theorem y_form (x : X) : skewY x = pauliZ x * pauliX x := by
  rw [← yx, mul_assoc, x_square, mul_one]

def Code.pushY (w : Code) (i : Fin n) := (w.pushZ i).pushX i

theorem Stamp.pushY (h : Stamp e A w) (i : Fin n) :
    Stamp e (A * skewY (e i)) (w.pushY i) := by
  rw [y_form,← mul_assoc]
  exact (h.pushZ i).pushX i

def Code.signum (w : Code) : ℤ := if w.s then -1 else 1

def Code.value (w : Code) : ℤ := if w.x = 0 then w.signum else 0

theorem Stamp.eval (h : Stamp e A w) : ev (emptyWave X) A = (w.value:ℂ) := by
  rw [← br_ev,h.vacuum]
  rw [br_smul,empty_ket e h.digits]
  simp only [Code.value, Code.signum, parity]
  split_ifs <;> norm_num

end FrustratedXXZ.Trial.Double
