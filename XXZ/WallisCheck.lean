module

public import XXZ.WallisBound

/-!
# Certified finite upper sums for the two positive lattice moments
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Momentum

open Finset Real

variable {L : ℕ} {x y z a b s t K : ℝ} {j k n : ℕ}

def roundW : ℕ → ℕ
  | 0 => 100000000
  | 1 => 63662000
  | n+2 => ((n+1) * roundW n) / (n+2) + 1

theorem round_bound (n : ℕ) : wallis n * 100000000 ≤ roundW n := by
  induction n using Nat.twoStepInduction with
  | zero => rw [wallis_zero,roundW]; norm_num
  | one =>
    rw [wallis_one,roundW,div_mul_eq_mul_div,div_le_iff₀ pi_pos]
    norm_num
    linarith [pi_gt_d6]
  | more n ih _ =>
    rw [wallis_recur,roundW,mul_assoc]
    have h : (n+1) * roundW n ≤ ((n+1) * roundW n / (n+2) + 1) * (n+2) := by
      exact (Nat.lt_mul_div_succ _ (by omega : 0 < n+2) |>.le).trans_eq (mul_comm _ _)
    have he : ((n:ℝ)+1) * (roundW n:ℝ) ≤
        (((n+1) * roundW n / (n+2) + 1 : ℕ):ℝ) * ((n:ℝ)+2) := by exact_mod_cast h
    apply le_trans (mul_le_mul_of_nonneg_left ih (by positivity))
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    exact he

def total (j : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total j n + roundW (2*n) * roundW (n+j) ^ 2

def certificate (j N : ℕ) :=
  total j N + 2 * 100000000 * roundW 1 * roundW (2*N)

theorem total_ge (j N : ℕ) : fee j N * (2*100000000^3) ≤ (total j N:ℝ) := by
  induction N with
  | zero => simp [fee,total]
  | succ n ih =>
    unfold fee at ih ⊢
    rw [sum_range_succ,total,add_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
    refine add_le_add ih ?_
    rw [show bin n * wallis (n+j)^2 / 2 * (2*100000000^3) =
      (wallis (2*n)*100000000) * (wallis (n+j)*100000000)^2 by unfold bin; ring]
    have hn := wallis_pos (2*n)
    have hj := wallis_pos (n+j)
    gcongr <;> exact round_bound _

theorem check_ge (hj : 1 ≤ j) (n N : ℕ) :
    fee j n * (2*100000000^3) ≤ (certificate j N:ℝ) := by
  refine le_trans (mul_le_mul_of_nonneg_right (tail_bound hj N n) (by norm_num)) ?_
  rw [certificate,add_mul,Nat.cast_add]
  refine add_le_add (total_ge ..) ?_
  rw [← wallis_one,bin]
  push_cast
  rw [show wallis 1 * wallis (2*N) * (2*100000000^3) =
      2 * 100000000 * (wallis 1 * 100000000) * (wallis (2*N)*100000000) by ring]
  have hp := wallis_pos (2*N)
  have hu := wallis_pos 1
  gcongr <;> first | exact round_bound _ | norm_num

set_option maxRecDepth 4000 in
theorem checks : certificate 1 40 ≤ 978000000000000000000000 ∧
    certificate 2 40 ≤ 746000000000000000000000 := by decide +kernel

theorem fees (n : ℕ) : fee 1 n ≤ 0.489 ∧ fee 2 n ≤ 0.373 := by
  have h₁ : (certificate 1 40:ℝ) ≤ 978000000000000000000000 := by exact_mod_cast checks.1
  have h₂ : (certificate 2 40:ℝ) ≤ 746000000000000000000000 := by exact_mod_cast checks.2
  exact ⟨by linarith only [h₁,check_ge (j:=1) le_rfl n 40],
    by linarith only [h₂,check_ge (j:=2) (by decide) n 40]⟩

end Momentum

end XY.Square
