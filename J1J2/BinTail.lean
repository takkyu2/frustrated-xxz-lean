module

public import J1J2.Offsets

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace TorusFee

variable {L n : ℕ} {x y r g K : ℝ} {p : Site L} {ω : State}

open Real

variable {N j : ℕ}

theorem bin_drop (n : ℕ) : bin n - bin (n+1) = bin n/(2*((n:ℝ)+1)) := by
  rw [bin_recur]
  field_simp
  ring

theorem price_diff (n : ℕ) :
    (2/π)*(bin n-bin (n+1)) = bin n*(wallis n*wallis (n+1))/2 := by
  rw [bin_drop,← wallis_mul n]
  field_simp

theorem step_upper (s : Slot) (j : ℕ) :
    bin (j+1)*unit s (j+1) ≤ (2/π)*(bin j-bin (j+1)) := by
  refine le_trans ?_ (pay_one (j:=1) le_rfl j)
  rw [mul_div_assoc]
  exact mul_le_mul (bin_le j) (unit_range s (j+1)).2
    ((by positivity : 0 ≤ wallis (j+1+6)^2/2).trans (unit_range s (j+1)).1) (bin_pos j).le

theorem step_lower (s : Slot) (j : ℕ) :
    (2/π)*(bin (j+6)-bin (j+6+1)) ≤ bin j*unit s j := by
  rw [price_diff,mul_div_assoc]
  apply mul_le_mul (show bin (j+6) ≤ bin j from wallis_anti (by omega : 2*j ≤ 2*(j+6))) _
    (by have := wallis_pos (j+6); have := wallis_pos (j+6+1); positivity) (bin_pos _).le
  apply le_trans _ (unit_range s j).1
  rw [sq]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (wallis_anti (by omega)) (wallis_pos _).le) (by norm_num)

def amount (s : Slot) (n : ℕ) := value n (unit s)

theorem balance (s : Slot) (hn : N ≤ n) :
    amount s N + (2/π)*bin (N+6) ≤ amount s n + (2/π)*bin (n+6) ∧
    amount s (n+1) + (2/π)*bin n ≤ amount s (N+1) + (2/π)*bin N := by
  induction n,hn using Nat.le_induction with
  | base => exact ⟨le_rfl,le_rfl⟩
  | succ j _ ih =>
    have ha (i : ℕ) : amount s (i+1) = amount s i + bin i*unit s i := sum_range_succ _ _
    constructor
    · rw [ha j,show j+1+6=j+6+1 by omega]
      linarith only [ih.1,step_lower s j]
    rw [ha (j+1)]
    linarith only [ih.2,step_upper s j]

theorem bin_tends : Tendsto bin atTop (𝓝 0) := by
  have ht : Tendsto (fun n : ℕ => ((n:ℝ)+1)) atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one)
      tendsto_natCast_atTop_atTop
  have hm : Tendsto (fun n : ℕ => (2/π) / ((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  have hu := (hm.const_mul 2).sqrt
  rw [mul_zero] at hu
  rw [Real.sqrt_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun n => (bin_pos _).le)
  intro n
  apply Real.le_sqrt_of_sq_le
  rw [← mul_div_assoc 2 (2/π),le_div_iff₀ (by positivity),← wallis_mul n]
  rw [sq]
  by_cases h : n = 0
  · subst n
    norm_num [wallis_zero,wallis_one]
    rw [← mul_div_assoc,le_div_iff₀ pi_pos]
    linarith [pi_lt_four]
  have hj : bin n ≤ wallis (n+1) := wallis_anti (by omega : n+1 ≤ 2*n)
  have hn : bin n ≤ wallis n := wallis_anti (by omega : n ≤ 2*n)
  have he := (bin_pos n).le
  have h0 := (wallis_pos n).le
  have h1 := (wallis_pos (n+1)).le
  have hp := mul_le_mul hn hj he h0
  linarith only [mul_le_mul_of_nonneg_left hp (show 0 ≤ (n:ℝ)+1 by positivity),
    mul_nonneg (show 0 ≤ (n:ℝ)+1 by positivity) (mul_nonneg h0 h1)]

end TorusFee
end FrustratedXXZ
