module

public import XXZ.CutKernel

/-!
# Torus inverse Fourier transform and the two scalar infrared charges
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Momentum

open Finset Real

variable {L : ℕ} {x y z a b s t K : ℝ} {j k n : ℕ}
variable {F : Finset Cell} {u v : Cell} {p : Site L}

variable {S : Site L → ℝ} {f : Cell → ℝ} {r A B : ℝ}

structure Profile (S : Site L → ℝ) (f : Cell → ℝ) (A B : ℝ) : Prop where
  pos : ∀ p, 0 ≤ S p
  words : ∀ x, ∑ p, (tone p (project L x)).re * S p = volume L * f x
  bound : ∀ p, 4*(1-gamma p)*S p^2 ≤ A + B*gamma p

def near (f : Cell → ℝ) := (f (step false) + f (step true))/2

theorem Profile.origin (h : Profile S f A B) : ∑ p, S p = volume L * f 0 := by
  have hz : project L 0 = 0 := by ext <;> simp [project]
  simpa only [hz,tone_zero,Complex.one_re,one_mul] using h.words 0

theorem Profile.first (h : Profile S f A B) : ∑ p, gamma p * S p = volume L * near f := by
  simp only [near,gamma,cosP,div_mul_eq_mul_div,add_mul,← sum_div,sum_add_distrib,h.words]
  ring

theorem Profile.window (h : Profile S f A B) (F : Finset Cell) :
    ∑ p, test F p * S p = volume L * Gram.square f F := by
  simp only [test,Gram.square,Gram.cross,div_mul_eq_mul_div,← sum_div,sum_mul]
  rw [sum_comm]
  simp only [mul_div_assoc',mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by rw [sum_comm]; simp only [h.words]

theorem Profile.estimate (h : Profile S f A B) (hr : 0 < r) (n : ℕ) {C : ℝ} (hc : 0 ≤ C)
    (hw : ∀ p : Site L, 1-test F p ≤ C * (1-gamma p)) :
    4*r*(near f - Gram.square f F - C/((n:ℝ)+1)*f 0) ≤
      (r^2+A)*avg L (charge 1 n) + B*avg L (charge 2 n) := by
  have hh := sum_le_sum (s := univ) fun p _ =>
    per_mode (gamma_hi p) (h.pos p) (h.bound p) hr n hc (test_nonneg F p) (hw p)
  simp only [← mul_sum,sum_add_distrib,sum_sub_distrib,h.origin,h.first,h.window] at hh
  rw [avg,avg,← mul_div_assoc,← mul_div_assoc,← add_div,le_div_iff₀ (volume_pos L)]
  linarith only [hh]

end Momentum

end XY.Square
