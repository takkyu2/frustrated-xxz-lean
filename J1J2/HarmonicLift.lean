module

public import J1J2.HarmonicLedger

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace TorusFee.Harmonic

open Sharp Moment

variable {L : ℕ} {x y u v : ℝ} {d : Cell}

variable {F G : ℝ → ℝ → ℝ} {b : ℕ → ℕ → ℝ}

theorem on_grid (h : Sums F x) (hh : ∀ s t, F (Real.cos s) (Real.cos t) =
    G (Real.cos s) (Real.cos t)) : Sums G x := by
  obtain ⟨a,ha,hb⟩ := h
  refine ⟨a,ha,fun n => Tendsto.congr ?_ (hb n)⟩
  intro L
  simp only [grid,cosP_eq,hh]

def left : ℕ → (ℕ → ℕ → ℝ) → (ℕ → ℕ → ℝ)
  | 0, b, i, j => b i j
  | 1, b, i, j => b (i+1) j
  | n+2, b, i, j => 2*left (n+1) b (i+1) j - left n b i j

def right : ℕ → (ℕ → ℕ → ℝ) → (ℕ → ℕ → ℝ)
  | 0, b, i, j => b i j
  | 1, b, i, j => b i (j+1)
  | n+2, b, i, j => 2*right (n+1) b i (j+1) - right n b i j

def Weighs (F : ℝ → ℝ → ℝ) (b : ℕ → ℕ → ℝ) :=
  ∀ i j, Sums (fun u v => F u v * (u^i*v^j)) (b i j)

theorem one_weighs : Weighs (fun _ _ => 1) entry := by
  intro i j
  simpa only [one_mul] using mono i j

theorem Weighs.left (h : Weighs F b) (n : ℕ) :
    Weighs (fun u v => basis n u * F u v) (Harmonic.left n b) := by
  induction n using Nat.twoStepInduction with
  | zero => simpa [basis,Harmonic.left,Weighs] using h
  | one =>
    intro i j
    apply (h (i+1) j).congr
    · intro u v
      simp only [basis]
      ring
    rfl
  | more n a c =>
    intro i j
    apply (((c (i+1) j).scale 2).add ((a i j).scale (-1))).congr
    · intro u v
      simp only [basis]
      ring
    rw [Harmonic.left]
    ring

theorem Weighs.right (h : Weighs F b) (n : ℕ) :
    Weighs (fun u v => basis n v * F u v) (Harmonic.right n b) := by
  induction n using Nat.twoStepInduction with
  | zero => simpa [basis,Harmonic.right,Weighs] using h
  | one =>
    intro i j
    apply (h i (j+1)).congr
    · intro u v
      simp only [basis]
      ring
    rfl
  | more n a c =>
    intro i j
    apply (((c i (j+1)).scale 2).add ((a i j).scale (-1))).congr
    · intro u v
      simp only [basis]
      ring
    rw [Harmonic.right]
    ring

def unitCost (a b : ℤ) := left a.natAbs (right b.natAbs entry)
def value (d : Cell) (i j : ℕ) :=
  (unitCost (shifted d).1 (shifted d).2 i j+unitCost (shifted d).2 (shifted d).1 i j)/2

theorem signal_weighs (d : Cell) : Weighs (takeGrid (signal d)) (value d) := by
  intro i j
  have h (a b : ℤ) := ((one_weighs.right b.natAbs).left a.natAbs) i j
  apply on_grid (F:=fun u v => group (shifted d) u v*(u^i*v^j))
  · apply (((h (shifted d).1 (shifted d).2).add (h (shifted d).2 (shifted d).1)).scale
      (1/2)).congr
    · intro u v
      unfold group wave
      ring
    unfold value unitCost
    ring
  intro s t
  rw [signal_shear]

end TorusFee.Harmonic
end FrustratedXXZ
