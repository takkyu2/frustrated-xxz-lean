module

public import XXZ.Quarter
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A telescoping estimate for the tails of both infrared series
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Momentum

open Finset Real

variable {L : ℕ} {x y z a b s t K : ℝ} {j k n : ℕ}

def bin (n : ℕ) := wallis (2*n)

theorem bin_pos (n : ℕ) : 0 < bin n := wallis_pos _

@[simp] theorem bin_zero : bin 0 = 1 := wallis_zero

theorem bin_recur (n : ℕ) :
    bin (n+1) = (2*(n:ℝ)+1)/(2*((n:ℝ)+1)) * bin n := by
  rw [bin,bin,mul_add,mul_one,wallis_recur]
  push_cast
  ring

theorem wallis_anti : Antitone wallis := by
  apply antitone_nat_of_succ_le
  intro i
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ 2 / π)
  refine intervalIntegral.integral_mono_on (by positivity)
    ((show Continuous (fun x => cos x ^ (i+1)) by fun_prop).intervalIntegrable ..)
    ((show Continuous (fun x => cos x ^ i) by fun_prop).intervalIntegrable ..) ?_
  intro x hx
  have h : 0 ≤ cos x := cos_nonneg_of_mem_Icc ⟨by linarith [hx.1,pi_pos],hx.2⟩
  rw [pow_succ]
  exact mul_le_of_le_one_right (pow_nonneg h _) (cos_le_one _)

theorem wallis_mul (n : ℕ) :
    ((n:ℝ)+1) * wallis n * wallis (n+1) = 2 / π := by
  induction n with
  | zero => simp [wallis_zero,wallis_one]
  | succ n ih =>
    rw [wallis_recur,← ih]
    push_cast
    field_simp
    ring

def fee (j N : ℕ) := ∑ n ∈ range N, bin n * wallis (n+j)^2/2

theorem pay_one (hj : 1 ≤ j) (n : ℕ) :
    bin n * wallis (n+j)^2/2 ≤ (2/π) * (bin n - bin (n+1)) := by
  have he : bin n - bin (n+1) = bin n/(2*((n:ℝ)+1)) := by
    rw [bin_recur]
    field_simp
    ring
  have hn := wallis_pos (n+j)
  have hi : wallis (n+j)^2 ≤ wallis n * wallis (n+1) := by
    rw [sq]
    exact mul_le_mul (wallis_anti (by omega)) (wallis_anti (by omega)) hn.le (wallis_pos n).le
  rw [he,← wallis_mul n]
  have hp := bin_pos n
  apply le_trans (b := bin n * (wallis n * wallis (n+1)) / 2) (by gcongr)
  apply le_of_eq
  field_simp

theorem tail_bound (hj : 1 ≤ j) (N n : ℕ) :
    fee j n ≤ fee j N + 2/π * bin N := by
  obtain he|he := le_total n N
  · exact le_add_of_le_of_nonneg (sum_le_sum_of_subset_of_nonneg (range_mono he)
      fun i _ _ => div_nonneg (mul_nonneg (bin_pos i).le (sq_nonneg _)) (by norm_num))
      (mul_nonneg (by positivity) (bin_pos N).le)
  suffices fee j n + 2/π * bin n ≤ fee j N + 2/π * bin N by
    exact le_of_add_le_of_nonneg_left this (mul_nonneg (by positivity) (bin_pos n).le)
  induction n, he using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    unfold fee at ih ⊢
    rw [sum_range_succ]
    linarith only [ih,pay_one hj n]

end Momentum

end XY.Square
