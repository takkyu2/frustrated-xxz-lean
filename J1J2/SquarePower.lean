module

public import J1J2.Shear

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace TorusFee

variable {L n : ℕ} {x y r g K : ℝ} {p : Site L} {ω : State}

/-- Normalized squared Fourier transform of the four-site elementary square. -/
def square (x y : ℝ) := (1+2*x+y)/4

theorem square_weight : Weight square := by
  intro L p
  have hl (a : Bool) : 0 ≤ 1+cosP p a := by rw [cosP_eq]; linarith [Real.neg_one_le_cos (angle (component p a))]
  have hu (a : Bool) : 1+cosP p a ≤ 2 := by rw [cosP_eq]; linarith [Real.cos_le_one (angle (component p a))]
  unfold square gamma nu
  constructor
  · linarith only [mul_nonneg (hl false) (hl true)]
  linarith only [mul_le_mul (hu false) (hu true) (hl true) (by norm_num)]

def mass0 (j : ℕ) :=
  (coefficient (j+2)*coefficient j + coefficient (j+1)^2)/2
def mass2 (j : ℕ) :=
  (coefficient (j+4)*coefficient j + coefficient (j+2)^2 +
    2*coefficient (j+3)*coefficient (j+1))/4

theorem square_power (j : ℕ) :
    Average (fun u v => square (u*v) (u^2+v^2-1)*(u*v)^j) (mass0 j) := by
  have h := (((powers (j+2) j).add (powers j (j+2))).add
    ((powers (j+1) (j+1)).scale 2)).scale (1/4)
  apply h.congr
  · intro u v
    unfold square
    rw [mul_pow]
    ring
  unfold mass0
  ring

theorem square_first (j : ℕ) :
    Average (fun u v => square (u*v) (u^2+v^2-1)*(u*v)^j*(u*v)) (mass0 (j+1)) := by
  refine (square_power (j+1)).congr (fun u v => ?_) rfl
  rw [pow_succ (u*v) j,mul_assoc]

theorem square_second (j : ℕ) :
    Average (fun u v => square (u*v) (u^2+v^2-1)*(u*v)^j*((u^2+v^2)/2)) (mass2 j) := by
  have h := ((((powers (j+4) j).add (powers j (j+4))).add
    ((powers (j+2) (j+2)).scale 2)).add
    (((powers (j+3) (j+1)).add (powers (j+1) (j+3))).scale 2)).scale (1/8)
  apply h.congr
  · intro u v
    unfold square
    rw [mul_pow]
    ring
  unfold mass2
  ring

variable {a b d : ℝ}

def value (n : ℕ) (m : ℕ → ℝ) := ∑ j ∈ range n, bin j * m j

theorem polynomial (n : ℕ) (a b d : ℝ) :
    Average (fun u v => square (u*v) (u^2+v^2-1) * (poly n (u*v) *
      (a+b*(u*v)+d*(u^2+v^2-1))))
    ((a-d)*value (n+1) mass0 + b*value (n+1) (fun j => mass0 (j+1)) +
      2*d*value (n+1) mass2) := by
  have hh (j : ℕ) := ((((square_power j).scale (a-d)).add
    ((square_first j).scale b)).add ((square_second j).scale (2*d))).scale (bin j)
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
