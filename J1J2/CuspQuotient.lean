module

public import J1J2.CuspRemainder
public import J1J2.CuspInterpolate

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix Finset

namespace CuspBound

open Cusp Time Expansion Selection Pulse.Iso Neel
open scoped ComplexOrder


namespace Taylor

variable {c : Weights} {D y : ℝ} {F : ℝ → State} {w : Word Cell}

def shifted (c : Weights) (ω : State) (w : Word Cell) (i : ℕ) : ℝ :=
  ((generator c)^[i+1] ω w).re / ((i+1).factorial:ℝ)

theorem quotient (c : Weights) (ω : State) (w : Word Cell) (m : ℕ) (t : ℝ) :
    (series c ω (m+1) t w).re = (ω w).re + t * Squares.value (shifted c ω w) m t := by
  unfold series Squares.value
  rw [sum_range_succ',Pi.add_apply,Complex.add_re,add_comm]
  simp only [pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,one_smul,
    Function.iterate_zero_apply,mul_sum]
  have hab (g : ℕ → State) : (∑ i ∈ range m, g i) w = ∑ i ∈ range m, g i w :=
    Finset.sum_apply _ _ _
  rw [hab,Complex.re_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.smul_apply,Complex.smul_re,smul_eq_mul,pow_succ]
  unfold shifted
  ring

theorem start (c : Weights) (ω : State) (w : Word Cell) (m : ℕ) (hm : 0 < m) :
    Squares.value (shifted c ω w) m 0 = (-Expansion.layer c ω w).re := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  simp [Squares.value,sum_range_succ',shifted]
  rfl

theorem small_error (hf : Time.Solution c F) (hc : Within D c) (hd : 0 < D)
    (m : ℕ) (hw : w.length ≤ 4) (hy : 0 ≤ y) (hu : 32*D*y ≤ 1/4) :
    ‖F y w - series c (F 0) (m+1) y w‖ ≤ (1/2:ℝ)^(2*m+1) := by
  apply (remainder hf hc hd (m+1) 0 hw hy).trans
  simp only [Time.error,zero_add,Nat.choose_self,Nat.cast_one,mul_one]
  rw [mul_assoc,← mul_pow]
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hu (m+1))
    (show (0:ℝ) ≤ 2 by norm_num)).trans_eq
  rw [show (1:ℝ)/4 = (1/2)^2 by norm_num, ← pow_mul,show 2*(m+1) = 2*m+1+1 by omega,
    pow_succ _ (2*m+1)]
  ring

end Taylor

end CuspBound
end FrustratedXXZ
