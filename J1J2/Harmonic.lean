module

public import J1J2.PolarTotal

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace TorusFee.Harmonic

open Sharp Moment

variable {L : ℕ} {x y u v : ℝ} {d : Cell}

def basis : ℕ → ℝ → ℝ
  | 0, _ => 1
  | 1, x => x
  | (n+2), x => 2*x*basis (n+1) x - basis n x

def wave (n : ℤ) := basis n.natAbs

theorem wave_neg (n : ℤ) : wave (-n) = wave n := by simp [wave]

theorem basis_cos (n : ℕ) (θ : ℝ) :
    basis n (Real.cos θ) = Real.cos (n*θ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [basis]
  | one => simp [basis]
  | more n h k =>
    rw [basis,k,h]
    push_cast
    rw [show (n+2:ℝ)*θ = (n+1:ℝ)*θ+θ by ring,
      show (n:ℝ)*θ = (n+1:ℝ)*θ-θ by ring, Real.cos_add, Real.cos_sub]
    ring

theorem wave_cos (i : ℤ) (θ : ℝ) :
    wave i (Real.cos θ) = Real.cos (i*θ) := by
  rw [wave,basis_cos]
  rcases le_total 0 i with hi|hi
  · rw [← Int.cast_natCast (R:=ℝ),Int.natCast_natAbs,abs_of_nonneg hi]
  rw [← Int.cast_natCast (R:=ℝ),Int.natCast_natAbs,abs_of_nonpos hi,Int.cast_neg,neg_mul,
    Real.cos_neg]

def group (d : Cell) (a b : ℝ) := (wave d.1 a * wave d.2 b + wave d.2 a * wave d.1 b)/2

theorem group_swap (d : Cell) (a b : ℝ) : group d a b = group d b a := by
  unfold group
  ring

def signal (d : Cell) (x y : ℝ) :=
  group d (x+Real.sqrt (x^2-y)) (x-Real.sqrt (x^2-y))

theorem signal_eq (d : Cell) (a b : ℝ) : signal d ((a+b)/2) (a*b) = group d a b := by
  unfold signal
  rw [show ((a+b)/2)^2-a*b = ((a-b)/2)^2 by ring,Real.sqrt_sq_eq_abs]
  rcases le_total b a with h|h
  · rw [abs_of_nonneg (by linarith),show (a+b)/2+(a-b)/2 = a by ring,
      show (a+b)/2-(a-b)/2 = b by ring]
  rw [abs_of_nonpos (by linarith),show (a+b)/2+-((a-b)/2) = b by ring,
    show (a+b)/2- -((a-b)/2) = a by ring,group_swap]

def shifted (d : Cell) : Cell := (d.1+d.2,d.1-d.2)

theorem signal_shear (d : Cell) (u v : ℝ) :
    takeGrid (signal d) (Real.cos u) (Real.cos v) =
      group (shifted d) (Real.cos u) (Real.cos v) := by
  have ha : (Real.cos (u+v)+Real.cos (u-v))/2 = Real.cos u * Real.cos v := by
    rw [Real.cos_add,Real.cos_sub]
    ring
  have hb : Real.cos (u+v)*Real.cos (u-v) = Real.cos u^2+Real.cos v^2-1 := by
    rw [Real.cos_add,Real.cos_sub]
    linear_combination -(Real.sin v)^2 * Real.sin_sq_add_cos_sq u +
      ((Real.cos u)^2-1) * Real.sin_sq_add_cos_sq v
  rw [takeGrid,← ha,← hb,signal_eq]
  simp only [group,shifted,wave_cos,Int.cast_add,Int.cast_sub]
  simp only [mul_add,mul_sub,add_mul,sub_mul,Real.cos_add,Real.cos_sub]
  ring

end TorusFee.Harmonic
end FrustratedXXZ
