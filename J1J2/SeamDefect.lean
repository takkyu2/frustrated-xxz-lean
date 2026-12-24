module

public import J1J2.SeamDot

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

namespace Seam

open XY Matrix Finset SquareBand
open scoped MatrixOrder

open XY.Square XY.Square.Neel

open Trial.Double

open Letter

open Lane

namespace Digits

variable {n : ℕ} {d : Digits n}


def total (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => total f n + f n

theorem total_eq (f : ℕ → ℕ) :
    ((total f n):ℝ) = ∑ i : Fin n, (f i.val:ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (f i : ℝ))]
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,Nat.cast_add,ih,sum_range_succ]

def gap (d : Digits n) (i j : ℕ) :=
  (d.right stay j i - (if i=j then (d.scale:ℤ)^2 else 0)).natAbs

def flowGap (d : Digits n) (i j : ℕ) :=
  (d.left stay i j - (if i=j then (d.scale:ℤ)^2 * d.mass i else 0)).natAbs

def budget (d : Digits n) (E R i : ℕ) :=
  decide (d.scale ≤ d.mass i * R^2) &&
    decide (total (d.gap i) n * E ≤ d.scale^2) &&
    decide (total (d.flowGap i) n * (E*R^2) ≤ d.scale^3)

def limits (d : Digits n) (E R : ℕ) :=
  (0 < E && 0 < R) && total d.mass n == d.scale && whole (d.budget E R) n

theorem Good.gap (h : d.Good) (i j : Fin n) :
    (d.gap i j:ℝ) = (d.scale:ℝ)^2 * |(Strip.gram d.amps - 1) i j| := by
  rw [Digits.gap,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,Int.cast_sub,h.right_stay,Matrix.sub_apply,Matrix.one_apply]
  conv_rhs => rw [← abs_of_nonneg (sq_nonneg (d.scale:ℝ)),← abs_mul]
  congr 1
  by_cases he : i=j <;> simp [he,Fin.val_inj]
  ring

theorem Good.flowGap (h : d.Good) (i j : Fin n) :
    (d.flowGap i j:ℝ) =
      (d.scale:ℝ)^3 * |(Strip.push d.amps (diagonal d.prob) - diagonal d.prob) i j| := by
  rw [Digits.flowGap,← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,Int.cast_sub,h.left_stay,Matrix.sub_apply,diagonal_apply]
  conv_rhs => rw [← abs_of_nonneg (show (0:ℝ) ≤ (d.scale:ℝ)^3 by positivity),← abs_mul]
  congr 1
  by_cases he : i=j
  · subst j
    simp [h.mass_eq]
    ring
  simp [he,Fin.val_inj]

theorem Good.unit (h : d.Good) (hu : total d.mass n = d.scale) : ∑ i, d.prob i = 1 := by
  simp only [prob, ← Finset.sum_div, ← total_eq,hu]
  exact div_self (by exact_mod_cast h.pos.ne')

theorem Good.input (_h : d.Good) : (diagonal d.prob).PosSemidef := by
  exact PosSemidef.diagonal fun i => by rw [prob]; positivity

end Digits

end Seam

end FrustratedXXZ
