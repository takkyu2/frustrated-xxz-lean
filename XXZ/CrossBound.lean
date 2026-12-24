module

public import XXZ.CompletionC

/-!
# Reflection pays the squared difference of real marginal expectations
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Mirror


open Matrix

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

theorem cross_left (X : Matrix m n ℂ) (A : Matrix m m ℂ) :
    cross (left X) A 1 = cross X A 1 := by
  simp only [cross,conjTranspose_one,Matrix.mul_one,left_adj,Matrix.mul_assoc,left_sq]

theorem cross_right (X : Matrix m n ℂ) (B : Matrix n n ℂ) :
    cross (right X) 1 B = cross X 1 B := by
  simp only [cross,Matrix.one_mul,right_adj]
  rw [trace_mul_cycle,trace_mul_cycle X,right_sq]

theorem cross_left' (X : Matrix m n ℂ) (A : Matrix m m ℂ) :
    cross (left X) 1 A = cross X A 1 := by
  simpa only [left_adj,cross_left] using cross_symm (left X) A 1

theorem cross_right' (X : Matrix m n ℂ) (B : Matrix n n ℂ) :
    cross (right X) B 1 = cross X 1 B := by
  simpa only [right_adj,cross_right] using cross_symm (right X) 1 B

omit [DecidableEq n] in
theorem cross_shift (X : Matrix m n ℂ) (A : Matrix m m ℂ) (B : Matrix n n ℂ) (r : ℝ) :
    cross X (A - (r:ℂ) • 1) B = cross X A B - r * cross X 1 B := by
  simp only [cross, Matrix.sub_mul, smul_mul, trace_sub, trace_smul, smul_eq_mul,
    Complex.sub_re,Complex.re_ofReal_mul]

omit [DecidableEq m] in
theorem cross_shift' (X : Matrix m n ℂ) (A : Matrix m m ℂ) (B : Matrix n n ℂ) (r : ℝ) :
    cross X A (B - (r:ℂ) • 1) = cross X A B - r * cross X A 1 := by
  rw [← cross_symm,cross_shift,cross_symm,cross_symm]

theorem reflected_bound (X : Matrix m n ℂ) (h : cross X 1 1 = 1)
    (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    2 * cross X A B + (cross X A 1 - cross X 1 B)^2 ≤
      cross (left X) A A + cross (right X) B B := by
  have he := reflection X (A - ((cross X A 1 - cross X 1 B:ℝ):ℂ) • 1) B
  rw [cross_shift,cross_shift,cross_shift',cross_shift',cross_left,cross_left',
      cross_left,h] at he
  linarith

end XY.Square.Mirror
