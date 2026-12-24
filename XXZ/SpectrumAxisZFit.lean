module

public import XXZ.SpectrumTables
public import XXZ.SpectrumAxisZPlus
public import XXZ.SpectrumAxisZMinus

/-!
# Certified trial moments for AxisZ
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Momentum.Spectrum

open Finset Matrix Instrument Pulse.Axis

variable {L n j : ℕ} {t K r s a b A B C D J x y z d : ℝ}
  {m : ℤ} {ψ : Wave (Site L)} {q : Bool} {p : Site L} {ω : State}

def testAxisZ : Trial :=
  table 0.305793 2.87199308 0.678858 3.19310508 93689031
    [-7501517,-247185412,3944236655,-41334817103,256474274363,-1015125594145,2656218512494,-4648466944774,5379963565796,-3950008390502,1665546800599,-307050346601]
    [12454759,-88368894,488624530,-3917259503,20259453734,-70322862085,166595828409,-270112954861,294743582675,-206905659889,84395113546,-15208570352]

theorem fitAxisZ : Fits testAxisZ true true 5 := by
  apply table_fit (by decide) (by norm_num)
  · intro x hx hy
    exact boundAxisZPlus hx hy
  · exact boundAxisZMinus

open Real

set_option maxHeartbeats 2000000 in
theorem momentsAxisZ : 0.782507 ≤ testAxisZ.m ∧ -0.032793 ≤ testAxisZ.n := by
  obtain ⟨w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13⟩ := moments
  norm_num [testAxisZ,table,measure,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13,wallis_zero,wallis_one]
  constructor <;> field_simp <;> linarith only [bounds_pi.1,bounds_pi.2]

end XY.Square.Momentum.Spectrum
