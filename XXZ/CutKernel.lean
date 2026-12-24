module

public import XXZ.PeakMode

/-!
# Soft cutoffs at zero momentum for a nonnegative torus structure factor
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Momentum

open Finset Real

variable {L : ℕ} {x y z a b s t K : ℝ} {j k n : ℕ}
variable {F : Finset Cell} {u v : Cell} {p : Site L}

variable {C W r A B : ℝ}

theorem clip (hx : 0 ≤ x) (hy : x ≤ 1) (n : ℕ) :
    (1-x) * x^n ≤ 1/((n:ℝ)+1) := by
  rw [le_div_iff₀ (by positivity)]
  have hi : ∑ _ ∈ range (n+1), x^n ≤ ∑ i ∈ range (n+1), x^i :=
    sum_le_sum fun i hi => pow_le_pow_of_le_one hx hy (Nat.lt_succ_iff.mp (mem_range.mp hi))
  have he := mul_le_mul_of_nonneg_right hi (sub_nonneg.mpr hy)
  rw [geom_sum_mul_neg,sum_const,card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one] at he
  linarith only [he,pow_nonneg hx (n+1)]

theorem factor_bound (hx : 0 ≤ x) (hy : x ≤ 1)
    (hm : 4*(1-x)*s^2 ≤ A+B*x) (r : ℝ) (n : ℕ) :
    4*r*(1-x^n)*s ≤ (r^2+A+B*x)*factor n x := by
  let f := factor n x
  have hf : 0 ≤ f := factor_nonneg n x
  have hc := cut_le n hx hy
  have h1 : 0 ≤ 1-x^n := sub_nonneg.mpr (pow_le_one₀ hx hy)
  have h2 : 1-x^n ≤ f^2*(1-x) := hc
  have h3 : (1-x^n)^2 ≤ f^2*(1-x) := by
    have hh := pow_nonneg hx n
    nlinarith only [h2,mul_nonneg h1 hh]
  have h4 : (2*(1-x^n)*s)^2 ≤ (A+B*x)*f^2 := by
    linear_combination (4*s^2)*h3 + f^2*hm
  by_cases hz : f=0
  · have he : 1-x^n = 0 := by rw [hz] at h2; nlinarith
    rw [show factor n x = 0 from hz,he]
    simp
  change _ ≤ _ * f
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne hf (Ne.symm hz))
  linarith only [h4,sq_nonneg (r*f - 2*(1-x^n)*s)]

theorem per_mode (hy : x ≤ 1) (hs : 0 ≤ s)
    (hm : 4*(1-x)*s^2 ≤ A+B*x) (hr : 0 < r) (n : ℕ)
    (hc : 0 ≤ C) (hw : 0 ≤ W) (he : 1-W ≤ C*(1-x)) :
    4*r*(x*s-W*s-C/((n:ℝ)+1)*s) ≤ (r^2+A)*charge 1 n x + B*charge 2 n x := by
  rcases le_total x 0 with hx|hx
  · simp only [charge,max_eq_left hx,zero_pow (by decide : 1 ≠ 0),zero_pow (by decide : 2 ≠ 0),
      zero_mul,mul_zero,add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      ((sub_nonpos.mpr ((sub_nonpos.mpr ((mul_nonpos_of_nonpos_of_nonneg hx hs).trans
        (mul_nonneg hw hs))).trans (by positivity))))
  have hi : x^(n+1)-W ≤ C/((n:ℝ)+1) := by
    have hu := mul_le_mul_of_nonneg_right he (pow_nonneg hx n)
    have ht := mul_le_mul_of_nonneg_left (clip hx hy n) hc
    have hl := mul_le_mul_of_nonneg_left (pow_le_one₀ hx hy (n := n)) hw
    have hv := mul_le_mul_of_nonneg_right hy (pow_nonneg hx n)
    rw [pow_succ]
    rw [div_eq_mul_one_div C]
    linarith only [hu,ht,hl,hv]
  simp only [charge,max_eq_right hx,pow_one]
  have hf := mul_le_mul_of_nonneg_left (factor_bound hx hy hm r n) hx
  rw [pow_succ] at hi
  linear_combination hf + 4*r*s*hi

end Momentum

end XY.Square
