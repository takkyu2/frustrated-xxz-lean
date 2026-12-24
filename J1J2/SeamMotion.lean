module

public import J1J2.SeamBlocks
public import J1J2.SeamSigns

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

namespace Seam

open XY Matrix Finset SquareBand
open scoped MatrixOrder

open XY.Square XY.Square.Neel

open Trial.Double

open Letter

open Lane


def read (q : ℕ) : Config Row := fun i => q.testBit i.val

theorem read_unique : ∀ a b : Fin 16, (∀ i, read a i = read b i) → a = b := by
  decide +kernel

def boardBits : Fin 16 ≃ Config Row :=
  Equiv.ofBijective (fun i => read i) (by
    rw [Fintype.bijective_iff_injective_and_card]
    exact ⟨fun i j h => read_unique i j (congrFun h),by simp [Config,Row]⟩)

def negFlag (q : ℕ) : ℤ := if q.testBit 4 then -1 else 1

def advance (i : Row) (b : Letter) (q : ℕ) : ℕ :=
  match b with
  | x => q ^^^ (1 <<< i.val)
  | y => (q ^^^ (1 <<< i.val)) ^^^ (if q.testBit i.val then 0 else 16)
  | z => q ^^^ (if q.testBit i.val then 16 else 0)

set_option maxHeartbeats 1500000 in
theorem advance_ok (b : Letter) : ∀ (i : Row) (q : Fin 32),
    advance i b q < 32 ∧
    (∀ j, read (advance i b q) j = flipAt i b (read q) j) ∧
    negFlag (advance i b q) = sign b (read q i) * negFlag q := by
  have he (i j : Row) (σ : Config Row) :
      XY.toggle i σ j = if j = i then !(σ i) else σ j := by
    by_cases hj : j=i <;> simp [XY.toggle,hj]
  cases b <;> simp only [flipAt,he] <;> decide +kernel

def move : Strand → ℕ → ℕ
  | [], q => q
  | (i,b)::w, q => advance i b (move w q)

theorem move_ok (w : Strand) (i : Fin 16) :
    move w i < 32 ∧ read (move w i) = flipped w (boardBits i) ∧
    negFlag (move w i) = factor w (boardBits i) := by
  induction w with
  | nil =>
    have hn : ∀ i : Fin 16, negFlag i = 1 := by decide +kernel
    exact ⟨lt_trans i.isLt (by decide),rfl,hn i⟩
  | cons a w ih =>
    obtain ⟨j,b⟩ := a
    obtain ⟨hu,hf,hs⟩ := ih
    obtain ⟨hu',hf',hs'⟩ := advance_ok b j ⟨move w i,hu⟩
    refine ⟨hu',?_,?_⟩
    · rw [flipped,← hf]
      exact funext hf'
    rw [factor,← hf,← hs]
    exact hs'

def key (w : Strand) := Lane.join 5 (move w) 16

def atKey (q i : ℕ) := (q >>> (5*i)) % 32

theorem key_ok (w : Strand) (i : Fin 16) : atKey (key w) i = move w i := by
  conv_rhs => rw [← Nat.mod_eq_of_lt (move_ok w i).1]
  apply Nat.eq_of_testBit_eq
  intro j
  rw [atKey,show 32=(2:ℕ)^5 from rfl,Nat.testBit_mod_two_pow,Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight]
  by_cases h : j < 5
  · rw [key,joined_bit _ _ _ _ i.isLt h]
  simp [h]

def stay := key []

end Seam

end FrustratedXXZ
