module

public import J1J2.Isotropic
public import XXZ.ColorThermo
public import XXZ.RebateOrder

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch


open XY.Square.Dots.Prism XY.Square.Dots.Prism.Curves

theorem plane_of_intervals (h : Secured false 445 1000) : PlaneBase := by
  intro K hk hk' ω hw
  have ht : (0:ℝ)<1/2 := by norm_num
  rcases le_total (100*K) (89*(1/2)) with hu|hu
  · exact ((Rebate.small ht hk hu).2.1 ω hw).le
  have hj : 0 < J (1/2) := by unfold J; norm_num
  apply plane_lower h ht (by linarith) (by linarith) _ _ hw
  · apply (le_div_iff₀ hj).mpr
    norm_num [unit,J]
    linarith
  norm_num [unit]
  exact (div_le_one hj).mpr (by unfold J; linarith)

theorem axis_of_intervals (h : Secured true 1000 1200) : AxisBase := by
  intro t ht ht'
  exact axis_order h t 1 ht (by linarith)

theorem from_intervals (hp : Secured false 445 1000) (hz : Secured true 1000 1200) :
    ∃ c δ : ℝ, 0 < c ∧ c ≤ 1/4 ∧ 0 < δ ∧ ∀ g, 0 ≤ g → g ≤ c →
      δ ≤ jump g ∧ ∀ η, 0 ≤ η → ∀ ω, Ground (1/2) η g ω → Ordered η ω :=
  all_of_reference radius_floor (plane_of_intervals hp) (axis_of_intervals hz)

end FrustratedXXZ
