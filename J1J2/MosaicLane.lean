module

public import J1J2.MosaicWalsh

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


theorem lane_nat {b : ℕ} (hb : 0 < b) (f : ℕ → ℕ)
    (h : ∀ j < n, f j < b) (hi : i < n) :
    (∑ j ∈ range n, f j * b^j) / b^i % b = f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    rw [sum_range_succ']
    simp only [pow_succ,← mul_assoc,← Finset.sum_mul,pow_zero,mul_one]
    rw [add_comm]
    cases i with
    | zero => rw [pow_zero,Nat.div_one,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (h 0 (by omega))]
    | succ i =>
      rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_right _ _ hb,
        Nat.div_eq_of_lt (h 0 (by omega)),zero_add]
      exact ih (fun j => f (j+1)) (fun j hj => h _ (by omega)) (by omega)

def lane (w word i : ℕ) : ℕ := (word >>> (w*i)) &&& (2^w-1)

theorem lane_eq {word : ℤ} (f : ℕ → ℤ) (h : ∀ j < n, 0 ≤ f j ∧ f j < (2:ℤ)^w)
    (he : word = ∑ j ∈ range n, f j * ((2:ℤ)^w)^j) (hi : i < n) :
    (lane w word.toNat i : ℤ) = f i := by
  let g := fun j => (f j).toNat
  have hnat : ∀ j < n, (g j : ℤ) = f j := fun j hj => Int.toNat_of_nonneg (h j hj).1
  have hb : ∀ j < n, g j < 2^w := by
    intro j hj
    rw [← Int.ofNat_lt,hnat _ hj]
    push_cast
    exact (h j hj).2
  have ht : word = ((∑ j ∈ range n, g j * (2^w)^j : ℕ):ℤ) := by
    rw [he]
    push_cast
    exact sum_congr rfl fun j hj => by rw [hnat _ (mem_range.mp hj)]
  rw [lane, Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow,pow_mul,ht,Int.toNat_natCast,
    lane_nat (by positivity) g hb hi, hnat _ hi]

theorem lane_lane {word : ℕ} (w block : ℕ) (hi : i < block) :
    lane w (lane (w*block) word j) i = lane w word (block*j+i) := by
  have hd : 2^w ∣ (2:ℕ)^(w*(block-i)) := by
    apply pow_dvd_pow
    exact Nat.le_mul_of_pos_right w (by omega)
  have hbe : w*block = w*i+w*(block-i) := by rw [← mul_add, Nat.add_sub_of_le hi.le]
  simp only [lane,Nat.and_two_pow_sub_one_eq_mod,Nat.shiftRight_eq_div_pow]
  rw [show 2^(w*block) = (2:ℕ)^(w*i)*2^(w*(block-i)) by rw [← pow_add,← hbe],
    Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ hd,Nat.div_div_eq_div_mul,
    ← pow_add,mul_add w (block*j) i,← mul_assoc]

end Mosaic
end FrustratedXXZ
