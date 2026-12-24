module

public import Mathlib

@[expose] public section
noncomputable section

open Finset

namespace FrustratedXXZ.CuspBound.Squares

variable {m n : ℕ} {h A : ℝ}

/-- Center a forward difference of even order at zero. -/
def weight (m k : ℕ) : ℝ := (-1 : ℝ) ^ (2*m-k) * (2*m).choose k

theorem magnitude (m k : ℕ) : |weight m k| = ((2*m).choose k : ℝ) := by
  simp [weight,abs_mul,abs_pow]

theorem moment (hn : n < m) :
    ∑ k ∈ range (2*m+1), weight m k * ((k:ℝ)-m)^(2*n) = 0 := by
  have he := fwdDiff_iter_eq_sum_shift (1:ℝ) (fun r => r^(2*n)) (2*m) (-(m:ℝ))
  rw [fwdDiff_iter_pow_eq_zero_of_lt (by omega),Pi.zero_apply] at he
  refine (sum_congr rfl fun k _ => ?_).trans he.symm
  simp only [weight,zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg,
    Int.cast_one, Int.cast_natCast,nsmul_eq_mul,mul_one]
  rw [sub_eq_neg_add]

def value (a : ℕ → ℝ) (m : ℕ) (x : ℝ) := ∑ i ∈ range m, a i * x^i

theorem cancels (a : ℕ → ℝ) (m : ℕ) (h : ℝ) :
    ∑ k ∈ range (2*m+1), weight m k * value a m (h*((k:ℝ)-m)^2) = 0 := by
  simp only [value,Finset.mul_sum]
  rw [sum_comm]
  apply sum_eq_zero
  intro i hi
  rw [← mul_zero (a i * h^i),← moment (mem_range.mp hi),mul_sum]
  exact sum_congr rfl fun k _ => by rw [pow_mul,mul_pow]; ring

theorem tail (m : ℕ) : ∑ i ∈ range m, 1 / ((i:ℝ)+1)^2 ≤ 2 := by
  let f (i : ℕ) : ℝ := 2 / ((i:ℝ)+1)
  calc
    _ ≤ ∑ i ∈ range m, (f i - f (i+1)) := by
      apply sum_le_sum
      intro i _
      unfold f
      push_cast
      field_simp
      linarith
    _ = f 0 - f m := sum_range_sub' _ _
    _ ≤ 2 := by simp [f]; positivity

theorem balanced (f : ℕ → ℝ) (he : ∑ k ∈ range (2*m+1), f k = 0) :
    f m = -∑ i ∈ range m, (f (m-1-i) + f (m+(i+1))) := by
  have hu := sum_range_reflect f m
  rw [show 2*m+1 = m+(m+1) by omega,sum_range_add,sum_range_succ',← hu] at he
  rw [sum_add_distrib]
  simp only [Nat.add_zero,Nat.sub_sub,add_comm 1] at he ⊢
  linarith

end FrustratedXXZ.CuspBound.Squares
