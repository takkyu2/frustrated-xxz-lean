module

public import XXZ.Sheet.Reflection.Completion

/-!
# Zero-temperature reflection comparison

Across one cut a real interaction has the form minus a sum of tensors
of matched operators. Nonnegative coefficients can be absorbed by taking
their square roots in the two operators. No commutation between distinct
operators on the same side is used.
-/
@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate

namespace SquareBand

namespace Reflection

open Matrix
open scoped MatrixOrder

variable {m n ι : Type} [Fintype m] [Fintype n] [Fintype ι]

structure Half (ι m : Type) where
  core : Matrix m m ℝ
  port : ι → Matrix m m ℝ

def weight (X : Matrix m n ℝ) : ℝ := trace (X * Xᴴ)

def value (A : Half ι m) (B : Half ι n) (X : Matrix m n ℝ) : ℝ :=
  trace (A.core * (X * Xᴴ)) + trace (B.core * (Xᴴ * X)) -
    ∑ i, cross X (A.port i) (B.port i)

def Lower (A : Half ι m) (B : Half ι n) (e : ℝ) : Prop :=
  ∀ X, e * weight X ≤ value A B X

@[simp] theorem weight_left (X : Matrix m n ℝ) : weight (left X) = weight X := by
  rw [weight, left_adj, left_sq, weight]

@[simp] theorem weight_right (X : Matrix m n ℝ) : weight (right X) = weight X := by
  rw [weight, right_adj, right_sq, trace_mul_comm, weight]

theorem weight_nonneg (X : Matrix m n ℝ) : 0 ≤ weight X :=
  (posSemidef_self_mul_conjTranspose X).trace_nonneg

theorem doubled (A : Half ι m) (B : Half ι n) (X : Matrix m n ℝ) :
    value A A (left X) + value B B (right X) ≤ 2 * value A B X := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => reflection X (A.port i) (B.port i)
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at h
  simp only [value, left_adj, left_sq, right_adj, right_sq]
  linarith

theorem lower_cut {A : Half ι m} {B : Half ι n} {a b : ℝ}
    (ha : Lower A A a) (hb : Lower B B b) : Lower A B ((a + b) / 2) := by
  intro X
  have hl := ha (left X)
  have hr := hb (right X)
  rw [weight_left] at hl
  rw [weight_right] at hr
  linarith [doubled A B X]

theorem double_strip {A : Half ι m} (h : Lower A A 0)
    (B : Half ι n) (X : Matrix m n ℝ) :
    value B B (right X) ≤ 2 * value A B X := by
  have ha := h (left X)
  rw [zero_mul] at ha
  linarith [doubled A B X]

/-- End energies of bounded size disappear when a strip is repeatedly reflected.
The index counts the doublings, so the physical length grows as 2^k. -/
theorem strip_comparison (E : ℕ → ℝ) (e C : ℝ)
    (hstep : ∀ k, E (k + 1) ≤ 2 * E k)
    (hbulk : ∀ k : ℕ, 2 ^ k * e - C ≤ E k) : e ≤ E 0 := by
  have hu (k : ℕ) : E k ≤ 2 ^ k * E 0 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      linarith [hstep k]
  have ht := tendsto_const_nhds (x := C) |>.div_atTop
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  have hb : e - E 0 ≤ 0 := by
    apply ge_of_tendsto ht
    filter_upwards with k
    rw [le_div_iff₀ (by positivity)]
    linarith [hbulk k, hu k]
  linarith

end Reflection

end SquareBand
