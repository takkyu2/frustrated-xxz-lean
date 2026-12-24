module

public import J1J2.MosaicCharacter
public import J1J2.StencilDigits

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Mosaic

open Sector Diag Fold

variable {n k d i j : ℕ} {σ τ : Spin n} {m : Table (Fin n)}

open Stencil

variable {w z : ℕ}


/-- Walsh character values on all computational basis states, represented as an integer table. -/
def walsh (w z : ℕ) : ℕ → ℤ
  | 0 => 1
  | n+1 =>
    let a := walsh w z n
    a + Fold.sign (z.testBit n) * shiftedZ a (w * 2^n)

theorem parity_low (z : ℕ) (hi : i < 2^n) :
    parity (z &&& i) (n+1) = parity (z &&& i) n := by
  rw [parity, Nat.testBit_and, Nat.testBit_lt_two_pow hi]
  simp [Fold.sign]

theorem parity_high (z : ℕ) (hi : i < 2^n) :
    parity (z &&& (2^n+i)) (n+1) = parity (z &&& i) n * Fold.sign (z.testBit n) := by
  rw [parity, Nat.testBit_and, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hi]
  suffices parity (z &&& (2^n+i)) n = parity (z &&& i) n by simp [this]
  rw [parity_prod,parity_prod]
  refine prod_congr rfl fun j _ => ?_
  rw [Nat.testBit_and,Nat.testBit_two_pow_add_gt j.isLt,Nat.testBit_and]

theorem walsh_eq (w z n : ℕ) :
    walsh w z n = ∑ i ∈ range (2^n), parity (z &&& i) n * ((2:ℤ)^w)^i := by
  induction n with
  | zero => simp [walsh,parity]
  | succ n h =>
    rw [walsh, Nat.pow_succ 2 n, mul_two, sum_range_add]
    congr 1
    · rw [h]
      exact sum_congr rfl fun i hi => by rw [parity_low z (mem_range.mp hi)]
    rw [shifted_eq,pow_mul,h,Finset.sum_mul,Finset.mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [parity_high z (mem_range.mp hi),pow_add]
    ring

theorem parity_abs (z n : ℕ) : |parity z n| = 1 := by
  have h := parity_sq z n
  have hh : parity z n = 1 ∨ parity z n = -1 := sq_eq_one_iff.mp (by rw [sq,h])
  rcases hh with hh|hh <;> simp [hh]

end Mosaic
end FrustratedXXZ
