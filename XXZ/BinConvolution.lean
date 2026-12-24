module

public import XXZ.WallisCheck

/-!
# Finite convolution of the central binomial coefficients
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Momentum

open Finset Real

variable {L : ℕ} {x y z a b s t K : ℝ} {j k n : ℕ}

def splitSum (n : ℕ) := ∑ j ∈ range (n+1), bin j * bin (n-j)

theorem flip_sum (n : ℕ) :
    ∑ i ∈ range (n+1), ((n:ℝ)-i) * (bin i * bin (n-i)) =
    ∑ i ∈ range (n+1), (i:ℝ) * (bin i * bin (n-i)) := by
  conv_rhs => rw [← sum_range_reflect]
  refine sum_congr rfl fun i hi => ?_
  have hl := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [Nat.add_sub_cancel,Nat.sub_sub_self hl,Nat.cast_sub hl,mul_comm (bin i)]

theorem twice (n : ℕ) :
    2 * (∑ i ∈ range (n+1), (i:ℝ) * (bin i * bin (n-i))) = n * splitSum n := by
  rw [two_mul,← flip_sum n]
  conv_lhs => rhs; rw [flip_sum]
  rw [← sum_add_distrib,splitSum,mul_sum]
  exact sum_congr rfl fun _ _ => by ring

theorem bin_linear (i : ℕ) : 2*((i:ℝ)+1) * bin (i+1) = (2*i+1) * bin i := by
  rw [bin_recur]
  field_simp

theorem split_eq (n : ℕ) : splitSum n = 1 := by
  induction n with
  | zero => simp [splitSum]
  | succ n ih =>
    apply mul_left_cancel₀ (show ((n+1:ℕ):ℝ) ≠ 0 by positivity)
    rw [← twice,sum_range_succ']
    simp only [Nat.cast_zero,zero_mul,add_zero,Nat.cast_add,Nat.cast_one,Nat.add_sub_add_right]
    have he (i : ℕ) : 2 * ((i+1:ℝ) * (bin (i+1) * bin (n-i))) =
        2*((i:ℝ) * (bin i * bin (n-i))) + bin i * bin (n-i) := by
      linear_combination bin (n-i) * bin_linear i
    simp only [mul_sum,he,sum_add_distrib]
    rw [← mul_sum,twice,← splitSum,ih]
    ring

end Momentum

end XY.Square
