module

public import XXZ.BondSums

/-!
# The real spin-current insertion and its gauge rotation
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Iso

variable {t K μ a b c v x C : ℝ} {ω η ξ : State}
  {V U : State → ℝ} {F : ℕ → State → ℝ}
  {A B : Spot} {d : Bool} {i j k : Cell}

open Selection Port

open Spectral
variable {z : ℂ} {D E : Spot}

def axial (i : Cell) : Spot := occ i - letter i false * letter i true

def spinCurrent (d : Bool) (e : Bool) :=
  exciter d 0 * axial (step e) + axial 0 * exciter d (step e)

def inserted (d : Bool) (e : Bool) (b c : ℝ) :=
  spinCurrent d e - (b • exciter d 0 + c • exciter d (step e))

theorem ex_true (i : Cell) (L : ℕ) (x : Site L) : exciter true i L x = sx (shiftMap L x i) := rfl
theorem ex_false (i : Cell) (L : ℕ) (x : Site L) : exciter false i L x = sy (shiftMap L x i) := rfl
theorem axial_at (i : Cell) (L : ℕ) (x : Site L) : axial i L x = sz (shiftMap L x i) := rfl

theorem current_at (e : Bool) (L : ℕ) (x : Site L) :
    spinCurrent false e L x = jy x (x+project L (step e)) := by
  simp only [spinCurrent,Pi.add_apply,Pi.mul_apply,ex_false,axial_at,shiftMap,
    project_zero,add_zero,jy]

theorem rotated_at (e : Bool) (L : ℕ) (x : Site L) :
    spinCurrent true e L x = jx x (x+project L (step e)) := by
  simp only [spinCurrent,Pi.add_apply,Pi.mul_apply,ex_true,axial_at,shiftMap,
    project_zero,add_zero,jx]

theorem axial_real (i : Cell) : RealSpot (axial i) :=
  ((RealSpot.single i true).prod (RealSpot.single i false)).sub
    ((RealSpot.single i false).prod (RealSpot.single i true))

theorem axial_turn (i : Cell) (z : ℂ) (hz : ‖z‖ = 1) : Turns z (axial i) (axial i) := by
  have he (d) : Turns z (letter i d * letter i (!d)) (letter i d * letter i (!d)) := by
    rw [letter_eq,letter_eq,← atWord_cat]
    have hh : factor z ([(i,d)] ++ [(i,!d)]) = 1 := by
      rw [factor,phase_constant hz]
      cases d <;> simp [XY.diff]
    simpa only [hh,one_smul] using Turns.atom (z := z) ([(i,d)] ++ [(i,!d)])
  exact (he true).sub (he false)

theorem spin_current (e : Bool) : Spin (spinCurrent false e) (spinCurrent true e) :=
  ((Spin.letter_pair 0 false).right (axial_real _) (axial_turn _)).plus
    ((Spin.letter_pair _ false).left (axial_real _) (axial_turn _))

theorem spin_insert (e : Bool) (b c : ℝ) :
    Spin (inserted false e b c) (inserted true e b c) :=
  (spin_current e).sub (((Spin.letter_pair 0 false).scale b).plus
    ((Spin.letter_pair _ false).scale c))

theorem current_probe (e : Bool) : Probe false (spinCurrent false e) := by
  refine ⟨(spin_current e).first.patch,?_⟩
  funext L x
  change (spinCurrent false e L x)ᴴ = -spinCurrent false e L x
  rw [current_at,jy_star (neighbor_ne L x e)]

theorem insert_probe (e : Bool) (b c : ℝ) : Probe false (inserted false e b c) :=
  (current_probe e).sub (((of_drive (drive false 0)).scale b).add
    ((of_drive (drive false _)).scale c))

theorem Spin.inverse (h : Spin A B) :
    Turns (-Complex.I) (Complex.I • A) B := by
  have hh := (h.move (-Complex.I) (by simp)).scale Complex.I
  simpa [smul_smul] using hh


end Iso

end XY.Square.Pulse
