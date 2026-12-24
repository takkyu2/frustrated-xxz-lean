module

public import J1J2.HarmonicBasis

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace TorusFee.Harmonic

open Sharp Moment

variable {L : ℕ} {x y u v : ℝ} {d : Cell}

variable {i j n m : ℕ}

def hop (f : Cell → ℝ) (d : Cell) :=
  (f (d.1+1,d.2) + f (d.1-1,d.2) + f (d.1,d.2+1) + f (d.1,d.2-1))/4

def diag (f : Cell → ℝ) (d : Cell) :=
  (f (d.1+1,d.2+1) + f (d.1-1,d.2+1) + f (d.1+1,d.2-1) + f (d.1-1,d.2-1))/4

theorem neighbors (a : ℤ) (t : ℝ) :
    wave (a+1) (Real.cos t)+wave (a-1) (Real.cos t) = 2*Real.cos t * wave a (Real.cos t) := by
  simp only [wave_cos,Int.cast_add,Int.cast_sub,Int.cast_one,add_mul,sub_mul,one_mul,
    Real.cos_add,Real.cos_sub]
  ring

theorem hop_group (d : Cell) (s t : ℝ) :
    hop (fun e => group e (Real.cos s) (Real.cos t)) d =
      group d (Real.cos s) (Real.cos t) * ((Real.cos s+Real.cos t)/2) := by
  simp only [hop, group]
  rw [show wave (d.1+1) (Real.cos s) = _ from eq_sub_of_add_eq (neighbors d.1 s),
    show wave (d.1+1) (Real.cos t) = _ from eq_sub_of_add_eq (neighbors d.1 t),
    show wave (d.2+1) (Real.cos s) = _ from eq_sub_of_add_eq (neighbors d.2 s),
    show wave (d.2+1) (Real.cos t) = _ from eq_sub_of_add_eq (neighbors d.2 t)]
  ring

theorem diag_group (d : Cell) (s t : ℝ) :
    diag (fun e => group e (Real.cos s) (Real.cos t)) d =
      group d (Real.cos s) (Real.cos t) * (Real.cos s*Real.cos t) := by
  simp only [diag, group]
  rw [eq_sub_of_add_eq (neighbors d.1 s),eq_sub_of_add_eq (neighbors d.1 t),
    eq_sub_of_add_eq (neighbors d.2 s),eq_sub_of_add_eq (neighbors d.2 t)]
  ring

theorem grids (s t : ℝ) :
    Real.cos s*Real.cos t = (Real.cos (s+t)+Real.cos (s-t))/2 ∧
    Real.cos s^2+Real.cos t^2-1 = Real.cos (s+t)*Real.cos (s-t) := by
  rw [Real.cos_add,Real.cos_sub]
  constructor
  · ring
  linear_combination (Real.sin t)^2 * Real.sin_sq_add_cos_sq s -
      ((Real.cos s)^2-1) * Real.sin_sq_add_cos_sq t

variable {F : ℝ → ℝ → ℝ} {a : Cell → ℝ}

def Integrated (F : ℝ → ℝ → ℝ) (a : Cell → ℝ) :=
  ∀ d, Sums (takeGrid (fun x y => signal d x y * F x y)) (a d)

theorem unity : Integrated (fun _ _ => 1) cost := by
  intro d
  simpa only [mul_one] using signal_cost d

theorem Integrated.hop (h : Integrated F a) :
    Integrated (fun x y => F x y*x) (Harmonic.hop a) := by
  intro d
  have h0 := ((((h (d.1+1,d.2)).add (h (d.1-1,d.2))).add
    (h (d.1,d.2+1))).add (h (d.1,d.2-1))).scale (1/4)
  apply on_grid (F:=fun u v => Harmonic.hop (fun e => takeGrid (signal e) u v) d * takeGrid F u v)
  · apply h0.congr
    · intro u v
      dsimp only [takeGrid,Harmonic.hop]
      ring
    unfold Harmonic.hop
    ring
  intro s t
  obtain ⟨h1,h2⟩ := grids s t
  simp only [takeGrid,h1,h2,signal_eq,hop_group]
  ring

theorem Integrated.diag (h : Integrated F a) :
    Integrated (fun x y => F x y*y) (Harmonic.diag a) := by
  intro d
  have h0 := ((((h (d.1+1,d.2+1)).add (h (d.1-1,d.2+1))).add
    (h (d.1+1,d.2-1))).add (h (d.1-1,d.2-1))).scale (1/4)
  apply on_grid (F:=fun u v => Harmonic.diag (fun e => takeGrid (signal e) u v) d * takeGrid F u v)
  · apply h0.congr
    · intro u v
      dsimp only [takeGrid,Harmonic.diag]
      ring
    unfold Harmonic.diag
    ring
  intro s t
  obtain ⟨h1,h2⟩ := grids s t
  simp only [takeGrid,h1,h2,signal_eq,diag_group]
  ring

end TorusFee.Harmonic
end FrustratedXXZ
