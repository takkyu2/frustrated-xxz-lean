module

public import J1J2.CircuitPressure

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ.Trial.Double

open XY XY.Square XY.Square.RotorBox Matrix Finset

variable {n : ℕ} {ι X : Type} [Fintype X] {e : Fin n ↪ X}
  {A B C : Op X} {u v : Bool}

/-- A mask is kept as a natural number for reduction of explicit local tests. -/
def readBit (e : Fin n ↪ X) (a : ℕ) : Config X :=
  fun x => decide (∃ i, e i = x ∧ a.testBit i.val = true)

def Inside (n a : ℕ) := ∀ j : ℕ, n ≤ j → a.testBit j = false

def pin (i : Fin n) : ℕ := 2^i.val

def ket (σ : Config X) : Wave X := fun τ => if τ = σ then 1 else 0

omit [Fintype X] in
theorem hit (e : Fin n ↪ X) (a : ℕ) (i : Fin n) :
    readBit e a (e i) = a.testBit i.val := by
  simp [readBit, e.injective.eq_iff]

omit [Fintype X] in
theorem cold (e : Fin n ↪ X) (a : ℕ) {x : X} (hx : ∀ i, e i ≠ x) :
    readBit e a x = false := by simp [readBit,hx]

omit [Fintype X] in
theorem zero_mask (e : Fin n ↪ X) : readBit e 0 = fun _ => false := by
  ext
  simp [readBit]

omit [Fintype X] in
theorem inside_pin {a : ℕ} (ha : Inside n a) (i : Fin n) : Inside n (a ^^^ pin i) := by
  intro j hj
  have h : i.val ≠ j := (lt_of_lt_of_le i.isLt hj).ne
  simp [pin,Nat.testBit_xor,ha j hj,h]

omit [Fintype X] in
theorem toggle_bit (e : Fin n ↪ X) (a : ℕ) (i : Fin n) :
    readBit e (a ^^^ pin i) = toggle (e i) (readBit e a) := by
  funext x
  by_cases h : ∃ j, e j = x
  · obtain ⟨j,rfl⟩ := h
    by_cases hi : i = j
    · subst j
      simp [toggle,hit,pin,Nat.testBit_xor]
    have ht := mt Fin.ext hi
    simp [toggle,hit,pin,Nat.testBit_xor,ht,
      Function.update_of_ne (e.injective.ne (Ne.symm hi))]
  push Not at h
  rw [toggle,Function.update_of_ne (Ne.symm (h i)),cold _ _ h,cold _ _ h]

theorem x_ket (x : X) (σ : Config X) :
    pauliX x *ᵥ ket σ = ket (toggle x σ) := by
  funext τ
  have hh : toggle x τ = σ ↔ τ = toggle x σ :=
    ⟨fun he => by rw [← he,toggle_twice x τ],fun he => by rw [he,toggle_twice x σ]⟩
  rw [pauliX,add_mulVec,Pi.add_apply,ladder_apply,ladder_apply]
  unfold ket
  simp only [← hh]
  cases ht : τ x <;> simp [toggle,ht]

theorem empty_ket {a : ℕ} (e : Fin n ↪ X) (ha : Inside n a) :
    br (emptyWave X) (ket (readBit e a)) = if a = 0 then 1 else 0 := by
  have hi : (fun _ => false) = readBit e a ↔ a = 0 := by
    constructor
    · intro h
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hk : i < n
      · have hp := congrFun h (e ⟨i,hk⟩)
        rw [hit] at hp
        simpa using hp.symm
      simp [ha i (le_of_not_gt hk)]
    rintro rfl
    exact (zero_mask e).symm
  simp [br,emptyWave,ket,show readBit e a = (fun _ => false) ↔ a = 0 from eq_comm.trans hi]

end FrustratedXXZ.Trial.Double
