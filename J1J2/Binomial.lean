module

public import J1J2.Dihedral

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace TorusFee

variable {L n : ℕ} {x y r g K : ℝ} {p : Site L} {ω : State}

/-- Truncated binomial-series polynomial evaluated across the entire interval [-1, 1]. -/
def poly (n : ℕ) (x : ℝ) := ∑ j ∈ range (n+1), bin j*x^j

theorem poly_succ (n : ℕ) (x : ℝ) :
    poly (n+1) x = poly n x + bin (n+1)*x^(n+1) := sum_range_succ _ _

@[simp] theorem poly_zero (x : ℝ) : poly 0 x = 1 := by simp [poly]

theorem bin_le (m : ℕ) : bin (m+1) ≤ bin m :=
  wallis_anti (by omega : 2*m ≤ 2*(m+1))

theorem poly_cap (hx : -1 ≤ x) (hy : x ≤ 1) (n : ℕ) : poly n x ≤ (n:ℝ)+1 := by
  apply (sum_le_sum (g:=fun _ => (1:ℝ)) ?_).trans (by simp)
  intro i _
  have ht : x^i ≤ 1 := (le_abs_self _).trans (by
    rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr ⟨hx,hy⟩))
  apply (mul_le_of_le_one_right (bin_pos i).le ht).trans
  simpa using (show bin i ≤ bin 0 from wallis_anti (by simp : 2*0 ≤ 2*i))

theorem odd_lower (hx : -1 ≤ x) (n : ℕ) : 1/2 ≤ poly (2*n+1) x := by
  induction n with
  | zero =>
    rw [mul_zero,poly_succ,poly_zero,bin_recur,bin_zero,pow_one]
    norm_num
    linarith
  | succ n ih =>
    rw [show 2*(n+1)+1 = 2*n+1+1+1 by omega,poly_succ,poly_succ,pow_succ x (2*n+1+1)]
    have hn : 0 ≤ bin (2*n+1+1) + bin (2*n+1+1+1)*x := by
      linarith only [bin_le (2*n+1+1),
        mul_le_mul_of_nonneg_left hx (bin_pos (2*n+1+1+1)).le]
    have he : Even (2*n+1+1) := ⟨n+1,by omega⟩
    linarith only [ih,mul_nonneg (he.pow_nonneg x) hn]

theorem lower (hx : -1 ≤ x) (n : ℕ) : 1/2 ≤ poly (2*n) x := by
  rcases le_total x 0 with h|h
  · have he := odd_lower hx n
    rw [poly_succ,pow_succ] at he
    have hz := mul_nonpos_of_nonneg_of_nonpos (bin_pos (2*n+1)).le
      (mul_nonpos_of_nonneg_of_nonpos ((even_two_mul n).pow_nonneg x) h)
    linarith only [hz,he]
  have hm : Monotone (fun i => poly i x) := by
    apply monotone_nat_of_le_succ
    intro i
    rw [poly_succ]
    exact le_add_of_nonneg_right (mul_nonneg (bin_pos _).le (pow_nonneg h _))
  have hu : poly 0 x ≤ poly (2*n) x := hm (Nat.zero_le _)
  rw [poly_zero] at hu
  linarith

theorem recurrence (n : ℕ) (x : ℝ) :
    ∃ d, HasDerivAt (poly n) d x ∧
      2*(1-x)*d = poly n x - (2*(n:ℝ)+1)*bin n*x^n := by
  induction n with
  | zero =>
    have he : poly 0 = fun _ => (1:ℝ) := funext poly_zero
    rw [he]
    exact ⟨0,hasDerivAt_const x _,by simp⟩
  | succ n ih =>
    obtain ⟨d,hd,he⟩ := ih
    have hj := (hasDerivAt_pow (n+1) x).const_mul (bin (n+1))
    have hu := hd.add hj
    rw [← show poly (n+1) = (poly n + fun y => bin (n+1)*y^(n+1)) from
      funext (poly_succ n)] at hu
    refine ⟨_,hu,?_⟩
    rw [poly_succ,Nat.add_sub_cancel,pow_succ]
    push_cast
    have hb : 2*((n:ℝ)+1)*bin (n+1) = (2*(n:ℝ)+1)*bin n := by
      rw [bin_recur]
      field_simp
    linear_combination he + x^n * hb

theorem squared_derivative (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => poly n y ^ 2 * (1-y))
      (-((2*(n:ℝ)+1)*bin n*x^n * poly n x)) x := by
  obtain ⟨d,hd,he⟩ := recurrence n x
  have hm := (hd.pow 2).mul ((hasDerivAt_id' x).const_sub (1:ℝ))
  convert hm using 1
  norm_num
  linear_combination -poly n x * he

theorem stable (n : ℕ) (hx : -1 ≤ x) (hy : x ≤ 0) :
    1 ≤ poly (2*n) x ^ 2 * (1-x) := by
  have ha : AntitoneOn (fun y => poly (2*n) y ^ 2 * (1-y)) (Set.Icc x 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun y _ => (squared_derivative (2*n) y).continuousAt.continuousWithinAt)
      (fun y _ => (squared_derivative (2*n) y).differentiableAt.differentiableWithinAt)
    intro y h
    have hh : y ∈ Set.Icc x 0 := interior_subset h
    rw [(squared_derivative (2*n) y).deriv]
    apply neg_nonpos.mpr
    have hb := bin_pos (2*n)
    have hc := (even_two_mul n).pow_nonneg y
    have hd : 0 ≤ poly (2*n) y := by linarith only [lower (hx.trans hh.1) n]
    exact mul_nonneg (mul_nonneg (by positivity) hc) hd
  have hm := ha (Set.left_mem_Icc.mpr hy) (Set.right_mem_Icc.mpr hy) hy
  have h0 (k : ℕ) : poly k 0 = 1 := by
    induction k with
    | zero => simp
    | succ k ih => simp [poly_succ,ih]
  simpa only [h0,sub_zero,one_pow,mul_one] using hm

def retain (n : ℕ) (x : ℝ) := 1 - max 0 x ^ (2*n+1)

theorem retain_pos (n : ℕ) (hy : x ≤ 1) : 0 ≤ retain n x :=
  sub_nonneg.mpr (pow_le_one₀ (le_max_left _ _) (max_le zero_le_one hy))

theorem retain_upper (n : ℕ) (x : ℝ) : retain n x ≤ 1 :=
  sub_le_self _ (by positivity)

theorem safe (n : ℕ) (hx : -1 ≤ x) (hy : x ≤ 1) :
    retain n x ≤ poly (2*n) x ^ 2 * (1-x) := by
  rcases le_total x 0 with h|h
  · exact (retain_upper ..).trans (stable n hx h)
  simpa only [retain,poly,Momentum.factor,max_eq_right h] using cut_le (2*n+1) h hy

end TorusFee
end FrustratedXXZ
