module

public import J1J2.Walk
public import XXZ.RebatePay

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

variable {L n : ℕ} {x T r A B C W ε : ℝ} {F : Finset Cell} {f : Cell → ℝ}

def series (n : ℕ) (x : ℝ) := ∑ i ∈ range n, x^i

def symbol (n : ℕ) (x : ℝ) := x * series n x

theorem series_nonneg (hx : -1 ≤ x) (hy : x ≤ 0) (n : ℕ) :
    0 ≤ series n x := by
  apply nonneg_of_mul_nonneg_left _ (show 0 < 1-x by linarith)
  rw [series,geom_sum_mul_neg]
  exact sub_nonneg.mpr ((le_abs_self _).trans (by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨hx,by linarith⟩)))

theorem series_sq (hx : 0 ≤ x) (hy : x ≤ 1) (n : ℕ) :
    series n x ≤ Momentum.factor n x ^ 2 := by
  rcases hy.eq_or_lt with rfl|hlt
  · have hi := diag_le n bin fun j => (bin_pos j).le
    change ∑ j ∈ range n, splitSum j ≤ (∑ i ∈ range n, bin i)^2 at hi
    simpa only [series,Momentum.factor,max_eq_right zero_le_one,one_pow,mul_one,
      split_eq] using hi
  apply le_of_mul_le_mul_right _ (sub_pos.mpr hlt)
  rw [series,geom_sum_mul_neg]
  exact cut_le n hx hy

theorem approx_factor (hx : 0 ≤ x) (hy : x ≤ 1) (hn : 0 < n)
    (hε : 0 ≤ ε) (hm : ∀ s : ℝ, 4*s*T ≤ A+B*x+ε+s^2*(1-x+ε)) :
    4*r*series n x*T ≤ (r^2+A+(1+r^2*n)*ε+B*x)*Momentum.factor n x := by
  let d := Momentum.factor n x
  let u := series n x
  have hd : 0 < d := sum_pos' (fun j _ => mul_nonneg (bin_pos _).le (by positivity))
    ⟨0,mem_range.mpr hn,by simp⟩
  have hu : 0 ≤ u := sum_nonneg fun _ _ => pow_nonneg hx _
  have hu' : u ≤ n := by
    have hh : u ≤ ∑ _ ∈ range n, (1:ℝ) := sum_le_sum fun i _ => pow_le_one₀ hx hy
    simpa using hh
  have hu'' : u*(1-x) ≤ 1 := by
    unfold u series
    rw [geom_sum_mul_neg]
    exact sub_le_self _ (pow_nonneg hx _)
  have ha : u^2*(1-x+ε) ≤ d^2*(1+n*ε) := by
    have hh := series_sq hx hy n
    change u ≤ d^2 at hh
    linear_combination u*hu'' + u*ε*hu' + (1+n*ε)*hh
  have hc := hm (r*u/d)
  field_simp at hc
  change 4*r*u*T ≤ _*d
  apply le_of_mul_le_mul_right _ hd
  linear_combination hc + r^2*ha

theorem mode_upper (hx : -1 ≤ x) (hy : x ≤ 1) (hn : 0 < n)
    (hε : 0 ≤ ε) (hr : 0 < r) (ht : 0 ≤ T)
    (hm : ∀ s : ℝ, 4*s*T ≤ A+B*x+ε+s^2*(1-x+ε)) :
    4*r*(symbol n x*T) ≤
      (r^2+A+(1+r^2*n)*ε)*Momentum.charge 1 n x + B*Momentum.charge 2 n x := by
  rcases le_total x 0 with ha|ha
  · simp only [Momentum.charge,max_eq_left ha,zero_pow (by decide : 1 ≠ 0),
      zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg ha (series_nonneg hx ha n)) ht)
  simp only [Momentum.charge,symbol,max_eq_right ha,pow_one]
  linear_combination x * approx_factor (r:=r) ha hy hn hε hm

theorem mode_lower (hy : x ≤ 1) (hp : Even n)
    (hc : 0 ≤ C) (hw : 0 ≤ W) (he : 1-W ≤ C*(1-x)) :
    x^(n+1)-W ≤ C/((n:ℝ)+1) := by
  rcases le_total x 0 with hx|hx
  · rw [pow_succ]
    exact (sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos (hp.pow_nonneg _) hx).trans hw)).trans
      (by positivity)
  have hu := mul_le_mul_of_nonneg_right he (pow_nonneg hx n)
  have ht := mul_le_mul_of_nonneg_left (clip hx hy n) hc
  have hl := mul_le_mul_of_nonneg_left (pow_le_one₀ hx hy (n := n)) hw
  have hv := mul_le_mul_of_nonneg_right hy (pow_nonneg hx n)
  rw [pow_succ,div_eq_mul_one_div C]
  linarith only [hu,ht,hl,hv]

end FrustratedXXZ
