module

public import XXZ.StaticBound
public import XXZ.BoardGate
public import XXZ.Infrared

/-!
# Gradient quadratic forms on periodic boxes and their exact eigenfunctions
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Momentum

open Finset Real

open Matrix Instrument Pulse.Axis

variable {L : ℕ} {p : Site L} {t K r s d A B : ℝ} {ψ : Wave (Site L)} {q : Bool}
  {u v : Site L → ℝ}

def eig (u : Site L → ℝ) (d : ℝ) : Prop :=
  ∀ x, ∑ a, (2*u x-u (x+project L (step a))-u (x-project L (step a))) = d*u x

def dir (u v : Site L → ℝ) :=
  ∑ a, ∑ x, (u x-u (x+project L (step a))) * (v x-v (x+project L (step a)))

theorem summation_by_parts (u v : Site L → ℝ) (a : Bool) :
    ∑ x, (u x-u (x+project L (step a))) * (v x-v (x+project L (step a))) =
    ∑ x, (2*u x-u (x+project L (step a))-u (x-project L (step a))) * v x := by
  let e := project L (step a)
  have he := Equiv.sum_comp (Equiv.addRight e) (fun x => (u x-u (x-e)) * v x)
  simp only [Equiv.coe_addRight,add_sub_cancel_right] at he
  calc
    _ = ∑ x, (u x-u (x+e)) * v x + ∑ x, (u (x+e)-u x) * v (x+e) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by unfold e; ring
    _ = _ := by
      rw [he,← sum_add_distrib]
      exact sum_congr rfl fun i _ => by unfold e; ring

theorem eig.form (h : eig u d) (v : Site L → ℝ) : dir u v = d*∑ x, u x * v x := by
  simp only [dir,summation_by_parts]
  rw [sum_comm]
  unfold eig at h
  simp only [← sum_mul,h,mul_sum,mul_assoc]

def lap (p : Site L) := 4 * (1-gamma p)
def cosWave (p : Site L) (x) := (tone p x).re
def sinWave (p : Site L) (x) := (tone p x).im

theorem lap_pos (p : Site L) : 0 ≤ lap p :=
  mul_nonneg (by norm_num) (sub_nonneg.mpr (gamma_hi p))

theorem cos_eig (p : Site L) : eig (cosWave p) (lap p) := by
  intro x
  simp only [Fintype.sum_bool,cosWave,lap,gamma,cosP,tone_add,tone_sub,Complex.mul_re,
    Complex.conj_re,Complex.conj_im]
  ring

theorem sin_eig (p : Site L) : eig (sinWave p) (lap p) := by
  intro x
  simp only [Fintype.sum_bool,sinWave,lap,gamma,cosP,tone_add,tone_sub,Complex.mul_im,
    Complex.conj_re,Complex.conj_im]
  ring

theorem wave_norm (p x : Site L) : cosWave p x ^ 2 + sinWave p x ^ 2 = 1 := by
  have he := congrArg Complex.re (tone_conj p x)
  simp only [cosWave,sinWave]
  simp [Complex.mul_re] at he
  nlinarith

theorem wave_prod (p x : Site L) (a : Bool) :
    cosWave p x * cosWave p (x+project L (step a)) +
      sinWave p x * sinWave p (x+project L (step a)) = cosP p a := by
  have he := wave_norm p x
  simp only [cosWave,sinWave,cosP,tone_add,Complex.mul_re,Complex.mul_im] at he ⊢
  linear_combination (tone p (project L (step a))).re * he

theorem wave_sum (p : Site L) :
    ∑ x, cosWave p x * cosWave p x + ∑ x, sinWave p x * sinWave p x = volume L := by
  simp only [← sum_add_distrib,← sq,wave_norm,sum_const,card_univ,nsmul_eq_mul,mul_one,volume]

end Momentum

end XY.Square
