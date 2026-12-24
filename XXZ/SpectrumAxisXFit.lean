module

public import XXZ.SpectrumTables
public import XXZ.SpectrumAxisXPlus
public import XXZ.SpectrumAxisXMinus

/-!
# Certified trial moments for AxisX
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Momentum.Spectrum

open Finset Matrix Instrument Pulse.Axis

variable {L n j : ℕ} {t K r s a b A B C D J x y z d : ℝ}
  {m : ℤ} {ψ : Wave (Site L)} {q : Bool} {p : Site L} {ω : State}

def testAxisX : Trial :=
  table 0.451284 5.164549 0.913039 4.25148 152603228
    [-3647492,-599065316,10874765231,-113779960083,705878805078,-2792990342501,7305891674593,-12781996362029,14790087818240,-10857162259416,4577484154214,-843837819802]
    [16861401,-140760686,941151142,-6801089204,31726125415,-99481682022,213487246189,-314262120389,311901854613,-199403057818,74128286072,-12174659006]

theorem fitAxisX : Fits testAxisX false true 5 := by
  apply table_fit (by decide) (by norm_num)
  · intro x hx hy
    rw [ite_eq_right (by decide),add_zero]
    exact boundAxisXPlus hx hy
  · exact boundAxisXMinus

open Real

set_option maxHeartbeats 2000000 in
theorem momentsAxisX : 1.334436 ≤ testAxisX.m ∧ -0.052322 ≤ testAxisX.n := by
  obtain ⟨w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13⟩ := moments
  norm_num [testAxisX,table,measure,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,wallis_zero,wallis_one]
  constructor <;> field_simp <;> linarith only [bounds_pi.1,bounds_pi.2]

end XY.Square.Momentum.Spectrum
