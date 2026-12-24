module

public import J1J2.SeamDigits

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


theorem Good.mass_eq (hd : d.Good) (i : Fin n) :
    (d.mass i.val:ℝ) = d.scale * d.prob i := by
  rw [prob,mul_div_cancel₀]
  exact_mod_cast hd.pos.ne'

theorem Good.left_eq (hd : d.Good) (w : Strand) (i j : Fin n) :
    (d.left (key w) i j : ℝ) = (d.scale:ℝ)^3 * front d.amps d.prob w i j := by
  rw [left,blockDot_eq hd.space,front,← Equiv.sum_comp boardBits]
  simp only [Matrix.sum_apply,Finset.mul_sum,Int.cast_sum,Matrix.smul_apply,smul_eq_mul]
  apply sum_congr rfl
  intro σ _
  rw [Matrix.mul_apply,Finset.mul_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro k _
  have hq : atKey (key w) σ < 32 := by rw [key_ok]; exact (move_ok w σ).1
  rw [(hd.entries _ hq k i).2.1,(hd.entries σ (by omega) k j).2.2,Int.cast_mul,
    Int.cast_mul,Int.cast_natCast,hd.shifted,hd.base,hd.mass_eq,Matrix.mul_diagonal,
    conjTranspose_apply,star_trivial]
  ring

theorem Good.right_eq (hd : d.Good) (w : Strand) (i j : Fin n) :
    (d.right (key w) i j : ℝ) = (d.scale:ℝ)^2 * rear d.amps w j i := by
  rw [right,blockDot_eq hd.space,rear,← Equiv.sum_comp boardBits]
  simp only [Matrix.sum_apply,Finset.mul_sum,Int.cast_sum,Matrix.smul_apply,smul_eq_mul]
  apply sum_congr rfl
  intro σ _
  rw [Matrix.mul_apply,Finset.mul_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro k _
  change ((d.entry (atKey (key w) σ) i k * d.entry σ j k : ℤ) : ℝ) = _
  rw [Int.cast_mul,hd.shifted,hd.base,conjTranspose_apply,star_trivial]
  ring

theorem Good.left_stay (hd : d.Good) (i j : Fin n) :
    (d.left stay i j : ℝ) = (d.scale:ℝ)^3 * Strip.push d.amps (diagonal d.prob) i j := by
  rw [stay,hd.left_eq,front,Strip.push]
  simp [factor,flipped]

theorem Good.right_stay (hd : d.Good) (i j : Fin n) :
    (d.right stay i j : ℝ) = (d.scale:ℝ)^2 * Strip.gram d.amps j i := by
  rw [stay,hd.right_eq,rear,Strip.gram]
  simp [factor,flipped]

end Digits

end Seam

end FrustratedXXZ
