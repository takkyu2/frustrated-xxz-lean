module

public import Mathlib

/-!
# Complex positive block completion and the two reflected purifications
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Mirror

-- The block argument is adapted from HoneycombLean.Reflection.Completion.
open scoped ComplexOrder
open scoped MatrixOrder Matrix
open Matrix

variable {m n : Type} [Fintype m] [Fintype n]

theorem trace_blocks (a : Matrix m m ℂ) (b : Matrix m n ℂ) (c : Matrix n m ℂ)
    (d : Matrix n n ℂ) : trace (fromBlocks a b c d) = trace a + trace d := by
  simp [Matrix.trace, Fintype.sum_sum_type]

theorem positiveDiag {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (ha : A.PosSemidef) (hb : B.PosSemidef) : (fromBlocks A 0 0 B).PosSemidef := by
  let x := CFC.sqrt A
  let y := CFC.sqrt B
  have hx : xᴴ = x := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hy : yᴴ = y := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian
  have hx' : x * x = A := CFC.sqrt_mul_sqrt_self _ ha.nonneg
  have hy' : y * y = B := CFC.sqrt_mul_sqrt_self _ hb.nonneg
  simpa only [fromBlocks_conjTranspose, hx, hy, fromBlocks_multiply, hx', hy',
    conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero] using
    posSemidef_self_mul_conjTranspose (fromBlocks x (0 : Matrix m n ℂ) 0 y)

def left (X : Matrix m n ℂ) := CFC.sqrt (X * Xᴴ)
def right (X : Matrix m n ℂ) := CFC.sqrt (Xᴴ * X)

theorem left_pos (X : Matrix m n ℂ) : (left X).PosSemidef :=
  nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)

theorem right_pos (X : Matrix m n ℂ) : (right X).PosSemidef :=
  nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)

@[simp] theorem left_sq (X : Matrix m n ℂ) : left X * left X = X * Xᴴ :=
  CFC.sqrt_mul_sqrt_self _ (posSemidef_self_mul_conjTranspose X).nonneg

@[simp] theorem right_sq (X : Matrix m n ℂ) : right X * right X = Xᴴ * X :=
  CFC.sqrt_mul_sqrt_self _ (posSemidef_conjTranspose_mul_self X).nonneg

@[simp] theorem left_adj (X : Matrix m n ℂ) : (left X)ᴴ = left X := (left_pos X).isHermitian

@[simp] theorem right_adj (X : Matrix m n ℂ) : (right X)ᴴ = right X := (right_pos X).isHermitian

theorem completion (X : Matrix m n ℂ) :
    (fromBlocks (left X) X Xᴴ (right X)).PosSemidef := by
  let S := fromBlocks (0 : Matrix m m ℂ) X Xᴴ 0
  let T := fromBlocks (left X) (0 : Matrix m n ℂ) 0 (right X)
  have hs : IsSelfAdjoint S := by
    change Sᴴ = S
    simp only [S, fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_conjTranspose]
  have ht : 0 ≤ T := (positiveDiag (left_pos X) (right_pos X)).nonneg
  have he : S * S = T * T := by simp [S, T, fromBlocks_multiply]
  have he' : CFC.abs S = T := by
    change CFC.sqrt (star S * S) = T
    rw [hs, he, CFC.sqrt_mul_self T ht]
  have hr : 0 ≤ T + S := by
    rw [← he', CFC.abs_add_self S hs, two_smul]
    exact add_nonneg (CFC.posPart_nonneg _) (CFC.posPart_nonneg _)
  simpa [T, S, fromBlocks_add] using nonneg_iff_posSemidef.mp hr

theorem trace_nonneg {A B : Matrix m m ℂ} (ha : A.PosSemidef) (hb : B.PosSemidef) :
    0 ≤ (trace (A * B)).re := by
  have h := (ha.conjTranspose_mul_mul_same (CFC.sqrt B)).trace_nonneg
  rw [trace_mul_cycle, (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg B)).isHermitian.eq,
    CFC.sqrt_mul_sqrt_self _ hb.nonneg, trace_mul_comm] at h
  exact h.1

def cross (X : Matrix m n ℂ) (A : Matrix m m ℂ) (B : Matrix n n ℂ) : ℝ :=
  (trace (A * X * Bᴴ * Xᴴ)).re

theorem cross_symm (X : Matrix m n ℂ) (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    cross Xᴴ B A = cross X A B := by
  have h := trace_conjTranspose (A * X * Bᴴ * Xᴴ)
  simp only [conjTranspose_mul, conjTranspose_conjTranspose] at h
  unfold cross
  rw [conjTranspose_conjTranspose, ← Complex.conj_re (trace (A * X * Bᴴ * Xᴴ)), ← Complex.star_def, ← h, trace_mul_comm X]
  simp only [Matrix.mul_assoc]

theorem reflection (X : Matrix m n ℂ) (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    2 * cross X A B ≤ cross (left X) A A + cross (right X) B B := by
  let L := fromBlocks A (0 : Matrix m n ℂ) 0 (-B)
  have h := trace_nonneg ((completion X).mul_mul_conjTranspose_same L) (completion X)
  simp only [L, fromBlocks_multiply, fromBlocks_conjTranspose, conjTranspose_neg,
    conjTranspose_zero, Matrix.zero_mul, Matrix.mul_zero, Matrix.neg_mul,
    Matrix.mul_neg, neg_neg, zero_add, add_zero, trace_blocks, trace_add, trace_neg, Complex.add_re, Complex.neg_re] at h
  have he := cross_symm X A B
  simp only [cross, left_adj, right_adj, conjTranspose_conjTranspose] at he ⊢
  linarith

theorem reflected_nonneg {X : Matrix m m ℂ} (hx : X.PosSemidef) (A : Matrix m m ℂ) :
    0 ≤ cross X A A := by
  rw [cross, hx.isHermitian.eq]
  exact trace_nonneg (hx.mul_mul_conjTranspose_same A) hx


end XY.Square.Mirror
