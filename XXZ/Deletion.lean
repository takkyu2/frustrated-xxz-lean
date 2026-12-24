module

public import Mathlib

/-!
# A deletion inequality for products of square roots of row sums
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Subsets


open Finset

variable {ι : Type}

theorem bernoulli (s : Finset ι) (p : ι → ℝ) (hp : ∀ i ∈ s, 0 ≤ p i)
    (hq : ∀ i ∈ s, p i ≤ 1) :
    1 - ∑ i ∈ s, p i ≤ ∏ i ∈ s, (1-p i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hv := ih (fun j h => hp j (mem_insert_of_mem h)) (fun j h => hq j (mem_insert_of_mem h))
    rw [sum_insert hi,prod_insert hi]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr (hq _ (mem_insert_self ..))))
    nlinarith only [mul_nonneg (hp _ (mem_insert_self ..))
      (sum_nonneg (s := s) fun j hj => hp j (mem_insert_of_mem hj))]

theorem average (s : Finset ι) (f : ι → ℝ) {a : ℝ} (ha : 0 < a) (hf : ∀ i ∈ s, 0 < f i)
    (h : a^s.card ≤ ∏ i ∈ s, f i) :
    s.card * a ≤ ∑ i ∈ s, f i := by
  have hu : 0 ≤ ∑ i ∈ s, Real.log (f i / a) := by
    rw [← Real.log_prod (fun i hi => (div_pos (hf i hi) ha).ne'),prod_div_distrib,prod_const]
    exact Real.log_nonneg ((one_le_div (by positivity)).mpr h)
  have hv := hu.trans (sum_le_sum fun i hi => Real.log_le_sub_one_of_pos (div_pos (hf i hi) ha))
  rw [sum_sub_distrib,← sum_div,sum_const,nsmul_eq_mul,mul_one,sub_nonneg,le_div_iff₀ ha] at hv
  exact hv

variable (b : ι → ι → ℝ) (s : Finset ι)

def row (i : ι) : ℝ := 1 + ∑ j ∈ s, b i j

def weight : ℝ := Real.sqrt (∏ i ∈ s, row b s i)

variable {b} (hb : ∀ i j, 0 ≤ b i j)
include hb

theorem row_pos (i : ι) : 0 < row b s i :=
  add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun j _ => hb i j)

theorem weight_pos : 0 < weight b s :=
  Real.sqrt_pos.mpr (prod_pos fun i _ => row_pos s hb i)

theorem weight_sq : weight b s ^ 2 = ∏ i ∈ s, row b s i :=
  Real.sq_sqrt (prod_pos (s := s) fun i _ => row_pos s hb i).le

theorem prod_bound (j : ι) :
    row b s j ^ s.card ≤ row b s j * ∏ i ∈ s, row b (s.erase i) j := by
  let a := row b s j
  have ha : 0 < a := row_pos s hb j
  have hp : ∀ i ∈ s, b j i / a ≤ 1 := by
    intro i hi
    rw [div_le_one ha]
    exact (single_le_sum (f := b j) (fun t _ => hb j t) hi).trans (le_add_of_nonneg_left zero_le_one)
  have he := bernoulli s (fun i => b j i / a) (fun i _ => div_nonneg (hb j i) ha.le) hp
  rw [← sum_div] at he
  have hq : 1 - (∑ i ∈ s, b j i) / a = 1 / a := by
    conv_lhs => rw [← div_self ha.ne',← sub_div]
    unfold a row
    ring
  have hu (i) (hi : i ∈ s) : 1 - b j i / a = row b (s.erase i) j / a := by
    rw [← div_self ha.ne',← sub_div]
    unfold a row
    rw [sum_erase_eq_sub hi]
    ring
  rw [hq,prod_congr rfl hu,prod_div_distrib,prod_const,div_le_div_iff₀ ha (by positivity),
    one_mul,mul_comm _ a] at he
  exact he

theorem deletion (h0 : ∀ i, b i i = 0) :
    s.card * weight b s ≤ ∑ i ∈ s, row b s i * weight b (s.erase i) := by
  apply average _ _ (weight_pos s hb) (fun i _ => mul_pos (row_pos s hb i) (weight_pos _ hb))
  apply le_of_sq_le_sq _ (prod_pos fun i _ => mul_pos (row_pos s hb i) (weight_pos _ hb)).le
  rw [← pow_mul,mul_comm _ 2,pow_mul,weight_sq s hb,← prod_pow,← prod_pow]
  have he (i : ι) (hi : i ∈ s) : (row b s i * weight b (s.erase i))^2 =
      row b s i * ∏ j ∈ s, row b (s.erase i) j := by
    have hr : row b (s.erase i) i = row b s i := by
      rw [row,row,sum_erase_eq_sub hi,h0,sub_zero]
    rw [mul_pow,weight_sq _ hb,← s.mul_prod_erase (fun j => row b (s.erase i) j) hi,hr,sq,mul_assoc]
  rw [prod_congr rfl he,prod_mul_distrib,prod_comm (f := fun i j => row b (s.erase i) j),
    ← prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun i _ => pow_nonneg (row_pos s hb i).le _) (fun i _ => prod_bound s hb i)

end XY.Square.Subsets
