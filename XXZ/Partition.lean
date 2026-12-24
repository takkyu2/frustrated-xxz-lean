module

public import XXZ.Deletion

/-!
# Exponential bound for a finite subset expansion with summable interactions
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Subsets


open Finset
variable {ι : Type} [Fintype ι]

theorem unmark (f : ι → Finset ι → ℝ) :
    (∑ s : Finset ι, ∑ i ∈ s, f i (s.erase i)) = ∑ s : Finset ι, ∑ i ∈ sᶜ, f i s := by
  have he (s : Finset ι) (F : ι → ℝ) :
      (∑ i ∈ s, F i) = ∑ i, if i ∈ s then F i else 0 := by
    rw [← Finset.sum_filter]
    simp
  rw [show (∑ s : Finset ι, ∑ i ∈ s, f i (s.erase i)) =
    ∑ s : Finset ι, ∑ i, if i ∈ s then f i (s.erase i) else 0 from
      sum_congr rfl fun s _ => he s _,sum_comm]
  conv_rhs => arg 2; ext s; rw [he]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [← sum_filter,← sum_filter]
  refine sum_bij' (fun s _ => s.erase i) (fun s _ => insert i s)
    (by simp) (by simp) ?_ ?_ (by simp)
  · exact fun s h => insert_erase (mem_filter.mp h).2
  · exact fun s h => erase_insert (mem_compl.mp (mem_filter.mp h).2)

variable (b : ι → ι → ℝ)

def Z (x : ℝ) := ∑ s : Finset ι, x^s.card * weight b s

def Z' (x : ℝ) := ∑ s : Finset ι, x^(s.card-1) * (s.card * weight b s)

theorem slope_Z (x : ℝ) : HasDerivAt (Z b) (Z' b x) x := by
  unfold Z Z'
  apply HasDerivAt.fun_sum
  intro s _
  convert ((hasDerivAt_id' x).fun_pow s.card).mul_const (weight b s) using 1
  ring

variable {b} (hb : ∀ i j, 0 ≤ b i j) (h0 : ∀ i, b i i = 0)
include hb

theorem row_sum {R : ℝ} (hR : ∀ j, ∑ i, b i j ≤ R) (s : Finset ι) :
    ∑ i ∈ sᶜ, row b s i ≤ Fintype.card ι + (s.card:ℝ)*R := by
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ sᶜ) (fun i _ _ => (row_pos s hb i).le)).trans ?_
  simp only [row,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one]
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  exact add_le_add le_rfl (sum_le_sum fun j _ => hR j)

include h0 in
theorem slope_le {R x : ℝ} (hR : ∀ j, ∑ i, b i j ≤ R) (hx : 0 ≤ x) :
    Z' b x ≤ Fintype.card ι * Z b x + R*x * Z' b x := by
  let f := fun i s => x^(Finset.card s) * weight b s * row b s i
  have hh (s : Finset ι) : x^(s.card-1) * (s.card * weight b s) ≤ ∑ i ∈ s, f i (s.erase i) := by
    refine (mul_le_mul_of_nonneg_left (deletion s hb h0) (pow_nonneg hx _)).trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro i hi
    have he : row b (s.erase i) i = row b s i := by rw [row,row,sum_erase_eq_sub hi,h0,sub_zero]
    unfold f
    rw [he,card_erase_of_mem hi]
    exact le_of_eq (by ring)
  unfold Z' Z
  apply le_trans (sum_le_sum (fun s _ => hh s))
  rw [unmark,mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro s _
  unfold f
  rw [← mul_sum]
  refine (mul_le_mul_of_nonneg_left (row_sum hb hR s)
    (mul_nonneg (pow_nonneg hx _) (weight_pos s hb).le)).trans ?_
  by_cases hs : s.card = 0
  · simp only [hs,Nat.cast_zero,zero_mul,add_zero,mul_zero]
    exact le_of_eq (by ring)
  have he : x^(s.card-1) * x = x^s.card := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
  rw [← he]
  exact le_of_eq (by ring)

omit hb in
theorem Z_zero : Z b 0 = 1 := by
  unfold Z
  rw [sum_eq_single_of_mem ∅ (mem_univ _)]
  · simp [weight]
  · intro s _ hs
    rw [zero_pow (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hs)),zero_mul]

include h0 in
theorem exponential {R x : ℝ} (hR : ∀ j, ∑ i, b i j ≤ R) (hr : 0 ≤ R)
    (hx : 0 ≤ x) (hs : R*x ≤ 1/2) :
    Z b x ≤ Real.exp (2 * Fintype.card ι * x) := by
  let C : ℝ := 2 * Fintype.card ι
  let F := fun y => Z b y * Real.exp (-(C*y))
  have he (y : ℝ) : HasDerivAt F ((Z' b y - C * Z b y) * Real.exp (-(C*y))) y := by
    unfold F
    convert (slope_Z b y).mul (((hasDerivAt_id' y).const_mul C).neg.exp) using 1
    simp only [Pi.neg_apply]
    ring
  have hm : AntitoneOn F (Set.Icc 0 x) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun y _ => (he y).continuousAt.continuousWithinAt)
      (fun y _ => (he y).differentiableAt.differentiableWithinAt)
    intro y hy
    have hy' : y ∈ Set.Icc 0 x := interior_subset hy
    have hz : 0 ≤ Z' b y := sum_nonneg fun s _ =>
      mul_nonneg (pow_nonneg hy'.1 _) (mul_nonneg (by positivity) (weight_pos s hb).le)
    have hh := slope_le hb h0 hR hy'.1
    rw [(he y).deriv]
    apply mul_nonpos_of_nonpos_of_nonneg _ (Real.exp_pos _).le
    unfold C
    linarith only [hh,mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hy'.2 hr).trans hs) hz]
  have hu := hm (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
  simp only [F,Z_zero,mul_zero,Real.exp_zero,div_one,Real.exp_neg,← div_eq_mul_inv,
    div_le_one (Real.exp_pos _)] at hu
  exact hu

omit hb in
theorem amplify {x c η : ℝ} (hx : 0 ≤ x) (_hc : 0 ≤ c) (hη : 0 < η) :
    η + c * Real.sqrt x ≤ 2*η * Real.sqrt (1+(c/η)^2*x) := by
  have he : c * Real.sqrt x ≤ η * Real.sqrt (1+(c/η)^2*x) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hx,mul_pow,Real.sq_sqrt (by positivity),div_pow]
    field_simp
    nlinarith [sq_nonneg η]
  have hv := mul_le_mul_of_nonneg_left (Real.one_le_sqrt.mpr
    (le_add_of_nonneg_right (mul_nonneg (sq_nonneg (c/η)) hx))) hη.le
  linarith only [he,hv]

omit [Fintype ι] in
theorem weight_bound {c η : ℝ} (hc : 0 ≤ c) (hη : 0 < η) (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (h : ∀ i ∈ s, f i ≤ ∑ j ∈ s, b i j) :
    ∏ i ∈ s, (η + c * Real.sqrt (f i)) ≤
    (2*η)^s.card * weight (fun i j => (c/η)^2 * b i j) s := by
  let d := fun i j => (c/η)^2 * b i j
  have hd (i j) : 0 ≤ d i j := mul_nonneg (sq_nonneg _) (hb _ _)
  have he : weight d s = ∏ i ∈ s, Real.sqrt (row d s i) :=
    Real.sqrt_prod _ (fun i _ => (row_pos s hd i).le)
  rw [he,← prod_const,← prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i hi => ?_
  refine (amplify (hf i hi) hc hη).trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt ?_) (by positivity))
  unfold row d
  rw [← mul_sum]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (h i hi) (sq_nonneg _))

end XY.Square.Subsets
