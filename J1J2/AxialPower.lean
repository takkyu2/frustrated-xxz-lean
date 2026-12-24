module

public import J1J2.FeeBands

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace TorusFee

variable {L n : ℕ} {x y r g K : ℝ} {p : Site L} {ω : State}

/-- Fourier weight for taking one lattice step from each endpoint of a nearest-neighbor bond. -/
def axial (x _ : ℝ) := (x^2+x^3)/2

theorem axial_weight : Weight axial := by
  intro L p
  have hl : 0 ≤ 1+gamma p := by linarith only [gamma_lo p]
  have hu : gamma p^2 ≤ 1 := by nlinarith only [gamma_hi p,gamma_lo p]
  have hh : 1+gamma p ≤ 2 := by linarith only [gamma_hi p]
  unfold axial
  constructor
  · linarith only [mul_nonneg (sq_nonneg (gamma p)) hl]
  linarith only [mul_le_mul hu hh hl zero_le_one]

theorem axial_power (j : ℕ) :
    Average (fun u v => axial (u*v) (u^2+v^2-1)*(u*v)^j) (axialMass j) := by
  have h := ((powers (j+2) (j+2)).add (powers (j+3) (j+3))).scale (1/2)
  apply h.congr
  · intro u v
    unfold axial
    rw [mul_pow _ _ j]
    ring
  unfold axialMass
  ring

theorem axial_first (j : ℕ) :
    Average (fun u v => axial (u*v) (u^2+v^2-1)*(u*v)^j*(u*v)) (axialMass (j+1)) := by
  refine (axial_power (j+1)).congr (fun u v => ?_) rfl
  rw [pow_succ (u*v) j,mul_assoc]

theorem axial_second (j : ℕ) :
    Average (fun u v => axial (u*v) (u^2+v^2-1)*(u*v)^j*((u^2+v^2)/2)) (axialSide j) := by
  have h := ((((powers (j+4) (j+2)).add (powers (j+2) (j+4))).add
    (powers (j+5) (j+3))).add (powers (j+3) (j+5))).scale (1/4)
  apply h.congr
  · intro u v
    unfold axial
    rw [mul_pow _ _ j]
    ring
  unfold axialSide
  ring

theorem axial_polynomial (n : ℕ) (a b d : ℝ) :
    Average (fun u v => axial (u*v) (u^2+v^2-1) * (poly n (u*v) *
      (a+b*(u*v)+d*(u^2+v^2-1))))
    ((a-d)*value (n+1) axialMass + b*value (n+1) (fun j => axialMass (j+1)) +
      2*d*value (n+1) axialSide) := by
  have hh (j : ℕ) := ((((axial_power j).scale (a-d)).add
    ((axial_first j).scale b)).add ((axial_second j).scale (2*d))).scale (bin j)
  induction n with
  | zero =>
    apply (hh 0).congr
    · intro u v
      simp only [poly_zero,bin_zero,pow_zero]
      ring
    simp [value]
  | succ n ih =>
    apply (ih.add (hh (n+1))).congr
    · intro u v
      rw [poly_succ]
      ring
    unfold value
    simp only [sum_range_succ]
    ring

end TorusFee
end FrustratedXXZ
