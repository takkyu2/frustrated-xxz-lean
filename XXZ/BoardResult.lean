module

public import XXZ.BoardRigid
public import XXZ.AxisModel

/-!
# Attaining the exact easy-axis moment in a periodic extreme state
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Axis

open Disk Neel Time CellOrder

variable {X : Type} [Fintype X] {L : ℕ} {U : Op (Site L)}
  {t K a b c s r ε δ : ℝ} {x y : Cell} {A B : Spot}
  {w : Observer} {ω η : State} {V : State → ℝ}


theorem mag_eq (ω : State) : mag ω = axisMoment ω := by
  have he (x : Cell) : occAt ω x = (corr ω x x).re := by
    change (corr ω (x+0) (x+0)).re = _
    rw [add_zero]
  simp only [mag_formula,axisMoment,square_eq,sum_map,color,he,block,smul_eq_mul,
    div_eq_inv_mul,Finset.mul_sum]

theorem magnitude (ht : 0 < t) (hk : 2*t < K) :
    ∃ ω, PeriodicExtreme t K (2*K) 1 ω ∧
      (∀ η, PeriodicMin t K (2*K) 1 η → |axisMoment η| ≤ axisMoment ω) ∧
      ∀ η, Minimizes t K (2*K) η → bz η = (axisMoment ω)^2 := by
  obtain ⟨ω,hw,hm⟩ := maximum t K
  refine ⟨ω,⟨hw.min,fun a b ha hb => hw.2 a ha b hb⟩,?_,?_⟩
  · intro η hη
    rw [← mag_eq,← mag_eq]
    exact max_bound hη hm
  intro η hη
  rw [← mag_eq]
  exact determined ht hk hw hm hη

end Axis

end XY.Square.Pulse
