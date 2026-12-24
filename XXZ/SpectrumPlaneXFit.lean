module

public import XXZ.SpectrumTables
public import XXZ.SpectrumPlaneXPlus
public import XXZ.SpectrumPlaneXMinus

/-!
# Certified trial moments for PlaneX
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Momentum.Spectrum

open Finset Matrix Instrument Pulse.Axis

variable {L n j : ℕ} {t K r s a b A B C D J x y z d : ℝ}
  {m : ℤ} {ψ : Wave (Site L)} {q : Bool} {p : Site L} {ω : State}

def testPlaneX : Trial :=
  table 0.057734 0.360127 0.499775 0.859872 14408490
    [-9402643,-19315792,249709185,-1775784166,7371960425,-18804295680,29813806183,-28620017914,15219904938,-3440450603]
    [10596895,-39126632,274230008,-1992265451,8792594204,-23996743322,40675115793,-41642702042,23546167683,-5642148020]

theorem fitPlaneX : Fits testPlaneX false false 2 := by
  apply table_fit (by decide) (by norm_num)
  · intro x hx hy
    exact boundPlaneXPlus hx hy
  · exact boundPlaneXMinus

open Real

set_option maxHeartbeats 2000000 in
theorem momentsPlaneX : 0.118911 ≤ testPlaneX.m ∧ -0.009801 ≤ testPlaneX.n := by
  obtain ⟨w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,w12,w13⟩ := moments
  norm_num [testPlaneX,table,measure,w2,w3,w4,w5,w6,w7,w8,w9,w10,w11,wallis_zero,wallis_one]
  constructor <;> field_simp <;> linarith only [bounds_pi.1,bounds_pi.2]

end XY.Square.Momentum.Spectrum
