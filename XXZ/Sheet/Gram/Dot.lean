module

public import XXZ.Sheet.Gram.Kernel
public import Mathlib

/-!
# Exact recovery of every signed dot product

The forward and reversed polynomials have nonnegative coefficients. Their
product has no cross-digit carries when the lane capacity exceeds the rank
times the square of the digit radix. No sign or rounding convention for an
external program enters the identity.
-/

@[expose] public section
namespace SquareBand
namespace Gram

open Polynomial Finset

def digit (w x i : ℕ) : ℕ := (x >>> (w * i)) % 2 ^ w

def entry (w x i : ℕ) : ℤ := (digit w x i : ℤ) - ↑(2 ^ (w-1) : ℕ)

noncomputable def ascending (w x k : ℕ) : ℕ[X] :=
  ∑ i ∈ range k, monomial i (digit w x i)

noncomputable def descending (w x : ℕ) : ℕ → ℕ[X]
  | 0 => 0
  | n + 1 => C (digit w x n) + X * descending w x n

theorem unpack_forward (w b x k : ℕ) :
    (unpack w b x k).forward = (ascending w x k).eval (2 ^ b) := by
  induction k with
  | zero => simp [unpack, ascending]
  | succ k ih =>
    rw [unpack, ascending, sum_range_succ, eval_add, eval_monomial]
    simp only [ih, Nat.shiftLeft_eq, ascending, digit, pow_mul]

theorem unpack_backward (w b x k : ℕ) :
    (unpack w b x k).backward = (descending w x k).eval (2 ^ b) := by
  induction k with
  | zero => simp [unpack, descending]
  | succ k ih =>
    rw [unpack, descending, eval_add, eval_C, eval_mul, eval_X]
    simp only [ih, digit, Nat.shiftLeft_eq, mul_comm]

theorem unpack_total (w b x k : ℕ) : (unpack w b x k).total = ∑ i ∈ range k, digit w x i := by
  induction k with
  | zero => simp [unpack]
  | succ k ih => rw [unpack, sum_range_succ]; simp only [ih, digit, add_comm]

theorem desc_coeff (w y k d : ℕ) :
    (descending w y k).coeff d = if d < k then digit w y (k - 1 - d) else 0 := by
  induction k generalizing d with
  | zero => simp [descending]
  | succ k ih =>
    rw [descending, coeff_add, coeff_C]
    cases d with
    | zero => simp
    | succ d =>
      rw [coeff_X_mul, ih]
      simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add, Nat.succ_lt_succ_iff]
      congr 2
      omega

theorem product_coeff (w x y k d : ℕ) :
    (ascending w x k * descending w y k).coeff d =
      ∑ i ∈ range k, digit w x i *
        (if i ≤ d then (descending w y k).coeff (d-i) else 0) := by
  rw [ascending, Finset.sum_mul, finsetSum_coeff]
  apply sum_congr rfl
  intro i _
  rw [← C_mul_X_pow_eq_monomial, mul_assoc, coeff_C_mul, coeff_X_pow_mul']

theorem product_lt (w b k : ℕ) (h : k * (2 ^ w) ^ 2 < 2 ^ b) (x y d : ℕ) :
    (ascending w x k * descending w y k).coeff d < 2 ^ b := by
  rw [product_coeff]
  apply lt_of_le_of_lt _ h
  have hd (v j : ℕ) : digit w v j ≤ 2 ^ w := (Nat.mod_lt _ (by positivity)).le
  calc
    _ ≤ ∑ _ ∈ range k, (2 ^ w) ^ 2 := by
      apply sum_le_sum
      intro i _
      rw [sq]
      apply Nat.mul_le_mul (hd x i)
      rw [desc_coeff]
      split_ifs <;> first | exact hd _ _ | exact Nat.zero_le _
    _ = _ := by simp

theorem recover (B : ℕ) (hB : 0 < B) (p : ℕ[X]) (h : ∀ d, p.coeff d < B) (m : ℕ) :
    (p.eval B / B ^ m) % B = p.coeff m := by
  induction m generalizing p with
  | zero =>
    have h₀ := congrArg (Polynomial.eval B) (divX_mul_X_add p)
    rw [eval_add, eval_mul, eval_X, eval_C] at h₀
    rw [pow_zero, Nat.div_one, ← h₀, add_comm, mul_comm, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (h 0)]
  | succ m ih =>
    have hd : p.eval B / B = p.divX.eval B := by
      have h₀ := congrArg (Polynomial.eval B) (divX_mul_X_add p)
      rw [eval_add, eval_mul, eval_X, eval_C] at h₀
      rw [← h₀, add_comm, mul_comm, Nat.add_mul_div_left _ _ hB,
        Nat.div_eq_of_lt (h 0), zero_add]
    rw [pow_succ', ← Nat.div_div_eq_div_mul, hd, ih _ (by intro d; rw [coeff_divX]; apply h),
      coeff_divX]

theorem central_eq {w b k : ℕ} (h : k * (2 ^ w) ^ 2 < 2 ^ b) (x y : ℕ) :
    central b k (unpack w b x k) (unpack w b y k) =
    ∑ i ∈ range k, digit w x i * digit w y i := by
  rw [central, unpack_forward, unpack_backward, ← eval_mul, Nat.shiftRight_eq_div_pow,
    pow_mul, recover _ (by positivity) _ (product_lt w b k h x y), product_coeff]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [ite_eq_left (by omega), desc_coeff, ite_eq_left (by omega),
    show k - 1 - (k - 1 - i) = i by omega]

theorem dot_eq {w b k : ℕ} (h : k * (2 ^ w) ^ 2 < 2 ^ b) (x y : ℕ) :
    dot w b k (unpack w b x k) (unpack w b y k) =
    ∑ i ∈ range k, entry w x i * entry w y i := by
  rw [dot, central_eq h, unpack_total, unpack_total]
  simp only [entry, Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_sum]
  simp_rw [sub_mul, mul_sub, sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  simp [sum_const]
  ring

end Gram

end SquareBand
