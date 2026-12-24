module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import XXZ.DiagonalGrid

/-!
# Closed scalar recurrence for the positive moments of the square symbol
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Momentum

open Finset Real

variable {L : ℕ} {x y z a b s t K : ℝ} {j k n : ℕ}

open intervalIntegral

def wallis (n : ℕ) := 2 / π * ∫ x in (0:ℝ)..π/2, cos x ^ n

theorem wallis_zero : wallis 0 = 1 := by
  simp [wallis]

theorem wallis_one : wallis 1 = 2 / π := by
  simp [wallis,integral_cos]

theorem wallis_recur (n : ℕ) :
    wallis (n+2) = ((n:ℝ)+1)/((n:ℝ)+2) * wallis n := by
  simp only [wallis,integral_cos_pow n,cos_pi_div_two,sin_zero,zero_pow (Nat.succ_ne_zero _),
    zero_mul,mul_zero,sub_zero,zero_div,zero_add]
  ring

theorem wallis_pos (n : ℕ) : 0 < wallis n := by
  induction n using Nat.twoStepInduction with
  | zero => rw [wallis_zero]; norm_num
  | one => rw [wallis_one]; positivity
  | more n hi _ => rw [wallis_recur]; positivity

theorem quarter_avg (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ x in (0:ℝ)..1, f (cosGrid x)) =
      1 / π * ∫ x in (0:ℝ)..π/2, (f (cos x) + f (-cos x)) := by
  have hi (a b) : IntervalIntegrable (fun x => f (cos x)) MeasureTheory.volume a b :=
    (hf.comp continuous_cos).intervalIntegrable ..
  have hn (a b) : IntervalIntegrable (fun x => f (-cos x)) MeasureTheory.volume a b :=
    (hf.comp continuous_cos.neg).intervalIntegrable ..
  have he := integral_comp_sub_left (a := (0:ℝ)) (b := π) (fun x => f (cos x)) (2*π)
  have he' := integral_comp_sub_left (a := (0:ℝ)) (b := π/2) (fun x => f (cos x)) π
  simp only [show 2*π-π=π by ring,sub_zero,cos_two_pi_sub] at he
  simp only [show π-π/2=π/2 by ring,sub_zero,cos_pi_sub] at he'
  simp only [cosGrid,← mul_assoc]
  rw [integral_comp_mul_left (fun x => f (cos x)) (by positivity : 2*π ≠ 0),
    mul_one,mul_zero,← integral_add_adjacent_intervals (hi 0 π) (hi π _),← he,
    ← integral_add_adjacent_intervals (hi 0 (π/2)) (hi _ _),← he',
    integral_add (hi _ _) (hn _ _),smul_eq_mul]
  ring

theorem quarter_abs (n : ℕ) : (∫ x in (0:ℝ)..1, |cosGrid x| ^ n) = wallis n := by
  rw [quarter_avg (fun x => |x| ^ n) (by fun_prop)]
  have he : (∫ x in (0:ℝ)..π/2, (|cos x| ^ n + |-cos x| ^ n)) =
      ∫ x in (0:ℝ)..π/2, 2 * cos x ^ n := by
    apply integral_congr
    rw [Set.uIcc_of_le (by positivity)]
    intro x hx
    dsimp only
    rw [abs_neg,abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [hx.1,pi_pos],hx.2⟩),two_mul]
  rw [he,integral_const_mul,wallis]
  ring

theorem quarter_plus (a : ℝ) (n : ℕ) :
    (∫ x in (0:ℝ)..1, (max 0 (a * cosGrid x)) ^ (n+1)) =
      |a| ^ (n+1) * wallis (n+1) / 2 := by
  rw [quarter_avg (fun x => max 0 (a*x) ^ (n+1)) (by fun_prop)]
  have he : (∫ x in (0:ℝ)..π/2,
      (max 0 (a*cos x) ^ (n+1) + max 0 (a * -cos x) ^ (n+1))) =
      ∫ x in (0:ℝ)..π/2, |a|^(n+1) * cos x ^ (n+1) := by
    apply integral_congr
    rw [Set.uIcc_of_le (by positivity)]
    intro x hx
    dsimp only
    have hc := cos_nonneg_of_mem_Icc (x := x) ⟨by linarith [hx.1,pi_pos],hx.2⟩
    rw [← abs_of_nonneg hc]
    rcases le_total 0 a with ha|ha
    · rw [abs_of_nonneg ha,max_eq_right (by positivity),
        max_eq_left (mul_nonpos_of_nonneg_of_nonpos ha (by simp)),zero_pow (by omega),add_zero,mul_pow]
    · rw [abs_of_nonpos ha,max_eq_left (mul_nonpos_of_nonpos_of_nonneg ha (abs_nonneg _)),
        max_eq_right (mul_nonneg_of_nonpos_of_nonpos ha (by simp)),zero_pow (by omega),zero_add,
        mul_neg,← neg_mul,mul_pow]
  rw [he,integral_const_mul,wallis]
  ring

theorem pos_moment (n : ℕ) :
    Tendsto (fun L => avg L (fun x => max 0 x ^ (n+1))) atTop (𝓝 (wallis (n+1)^2/2)) := by
  have he := avg_limit (f := fun x => max 0 x ^ (n+1)) (by fun_prop)
  simp only [squareMean,quarter_plus,integral_div,integral_mul_const,quarter_abs] at he
  simpa only [pow_two] using he

end Momentum

end XY.Square
