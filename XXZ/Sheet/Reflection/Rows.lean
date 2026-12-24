module

public import XXZ.Sheet.Reflection.Boundary

/-! Absolute row sums, including the contraction test in the strip witness. -/
@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate

namespace SquareBand

namespace Reflection
open Matrix Finset
open scoped MatrixOrder

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
theorem row_quadratic {A : Matrix n n ℝ} (ha : A.IsHermitian) {c : ℝ}
    (h : ∀ i, ∑ j, |A i j| ≤ c) (x : n → ℝ) :
    x ⬝ᵥ (A *ᵥ x) ≤ c * (x ⬝ᵥ x) := by
  have aux (i j : n) :
      2 * (x i * (A i j * x j)) ≤ |A i j| * x i ^ 2 + |A i j| * x j ^ 2 := by
    rcases le_total (0 : ℝ) (A i j) with h₀ | h₀
    · rw [abs_of_nonneg h₀]
      nlinarith [mul_nonneg h₀ (sq_nonneg (x i - x j))]
    · rw [abs_of_nonpos h₀]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg h₀ (sq_nonneg (x i + x j))]
  have hh := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => aux i j
  simp only [← Finset.mul_sum, sum_add_distrib] at hh
  have he : (∑ i, ∑ j, |A i j| * x j ^ 2) = ∑ i, ∑ j, |A i j| * x i ^ 2 := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [show A j i = A i j by simpa using ha.apply i j]
  have hb : (∑ i, ∑ j, |A i j| * x i ^ 2) ≤ c * (x ⬝ᵥ x) := by
    rw [dotProduct, Finset.mul_sum]
    apply sum_le_sum
    intro i _
    rw [← Finset.sum_mul, ← sq]
    exact mul_le_mul_of_nonneg_right (h i) (sq_nonneg _)
  rw [he] at hh
  change 2 * (x ⬝ᵥ (A *ᵥ x)) ≤ _ at hh
  linarith

theorem row_upper {A : Matrix n n ℝ} (ha : A.IsHermitian) {c : ℝ}
    (h : ∀ i, ∑ j, |A i j| ≤ c) : (c • (1 : Matrix n n ℝ) - A).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · unfold IsHermitian
    rw [conjTranspose_sub, conjTranspose_smul, star_trivial, conjTranspose_one, ha.eq]
  intro x
  rw [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, sub_nonneg]
  exact row_quadratic ha h x

theorem row_contraction (U : Matrix m n ℝ) (h : ∀ i, ∑ j, |(Uᴴ * U) i j| ≤ 1) :
    (1 - Uᴴ * U).PosSemidef := by
  simpa only [one_smul] using row_upper (posSemidef_conjTranspose_mul_self U).isHermitian h

theorem compressed_boundary (C : Matrix n n ℝ) {w : n → ℝ} (hw : ∀ i, 0 < w i)
    (hc : Cᴴ = C ∨ Cᴴ = -C) [DecidableEq m] (U : Matrix m n ℝ)
    (hu : ∀ i, ∑ j, |(Uᴴ * U) i j| ≤ 1) :
    (pair (U * boundary C w * Uᴴ) (U * C * Uᴴ)).PosSemidef :=
  boundary_positive C hw hc U (row_contraction U hu)

end Reflection

end SquareBand
