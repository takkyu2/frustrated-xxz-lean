module

public import XXZ.Weighted
public import XXZ.Star

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ.Sharp

open XY XY.Square Finset Matrix

variable {ω η : State}

open Diag Star

def diff (d : Direction) (σ : Config Sites) : ℝ :=
  if σ none = σ (some d) then 0 else 1

def count (σ : Config Sites) := ∑ d, diff d σ

def fee (d : Direction) (σ : Config Sites) :=
  diff d σ * ((5-count σ)/count σ)

theorem diff_nn (d : Direction) (σ : Config Sites) : 0 ≤ diff d σ := by
  unfold diff; split <;> norm_num

theorem count_nn (σ : Config Sites) : 0 ≤ count σ :=
  sum_nonneg fun d _ => diff_nn d σ

theorem count_le (σ : Config Sites) : count σ ≤ 4 := by
  refine le_trans (b:=∑ _d : Direction, (1:ℝ))
    (sum_le_sum fun d _ => show diff d σ ≤ 1 by unfold diff; split <;> norm_num) ?_
  simp [Direction]

theorem fee_nn (d : Direction) (σ : Config Sites) : 0 ≤ fee d σ :=
  mul_nonneg (diff_nn d σ) (div_nonneg (by linarith only [count_le σ]) (count_nn σ))

theorem count_flip (d : Direction) (σ : Config Sites) (h : σ none ≠ σ (some d)) :
    count (Diag.flip none (some d) σ) = 5-count σ := by
  have he (e : Direction) : diff e (Diag.flip none (some d) σ) =
      (1 - diff e σ) + if e = d then 1 else 0 := by
    by_cases he : e = d
    · subst e
      simp [diff,Diag.flip,h,Ne.symm h]
    simp [diff,Diag.flip,Equiv.swap_apply_of_ne_of_ne,he]
    cases ha : σ none <;> cases hb : σ (some d) <;> cases hc : σ (some e) <;>
      simp [ha,hb] at h <;> norm_num
  simp only [count,he,sum_add_distrib,sum_sub_distrib]
  simp [Direction]
  ring

theorem charge (d : Direction) (σ : Config Sites) (h : σ none ≠ σ (some d)) :
    (1:ℝ)^2 ≤ fee d σ * fee d (Diag.flip none (some d) σ) := by
  have hp : 0 < count σ := lt_of_lt_of_le (show 0 < diff d σ by simp [diff,h])
    (single_le_sum (f:=fun e => diff e σ) (fun e _ => diff_nn e σ) (mem_univ d))
  have hq : 0 < 5-count σ := by linarith only [count_le σ]
  have ha : diff d (Diag.flip none (some d) σ) = 1 := by simp [diff,Diag.flip,Ne.symm h]
  rw [fee,fee,ha,count_flip d σ h,show diff d σ = 1 by simp [diff,h]]
  field_simp
  linarith

theorem amount (σ : Config Sites) : ∑ d, fee d σ ≤ 5-count σ := by
  simp only [fee,← sum_mul]
  change count σ * ((5-count σ)/count σ) ≤ _
  by_cases hz : count σ = 0
  · rw [hz]; norm_num
  rw [mul_div_cancel₀ _ hz]

end FrustratedXXZ.Sharp
