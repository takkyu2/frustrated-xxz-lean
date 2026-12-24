module

public import XXZ.SpectrumTables
public import XXZ.SpectrumPlaneZPlus
public import XXZ.SpectrumPlaneZMinus

/-!
# Certified trial moments for PlaneZ
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Momentum.Spectrum

open Finset Matrix Instrument Pulse.Axis

variable {L n j : ℕ} {t K r s a b A B C D J x y z d : ℝ}
  {m : ℤ} {ψ : Wave (Site L)} {q : Bool} {p : Site L} {ω : State}

def testPlaneZ : Trial :=
  table 0.078617 0.69166 0.645487 0.04573111 23307469
    [-10004487,-38032731,521066730,-3964938577,17188895248,-45203418195,73299167338,-71577897277,38572547606,-8810107711]
    [11187062,-8401310,45428575,-222657402,699883670,-1416054792,1838610795,-1479571794,671375699,-131251091]

theorem fitPlaneZ : Fits testPlaneZ true false 2 := by
  apply table_fit (by decide) (by norm_num)
  · intro x hx hy
    rw [ite_eq_right (by decide),add_zero]
    exact boundPlaneZPlus hx hy
  · exact boundPlaneZMinus

open Real

set_option maxHeartbeats 2000000 in
theorem momentsPlaneZ : 0.222175 ≤ testPlaneZ.m ∧ -0.030987 ≤ testPlaneZ.n := by
  obtain ⟨w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13⟩ := moments
  norm_num [testPlaneZ,table,measure,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,wallis_zero,wallis_one]
  constructor <;> field_simp <;> linarith only [bounds_pi.1,bounds_pi.2]

end XY.Square.Momentum.Spectrum
