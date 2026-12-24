module

public import J1J2.DiamondWeights
public import J1J2.PlaneXYBound
public import J1J2.StreamXYBound
public import J1J2.Twirl

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Diamond

open Sector Stencil TorusFee

variable {ω : State} {K g c d e f Q x : ℝ}

namespace Blue


theorem energy (hk : 0 ≤ K) (hg : 0 ≤ g) (hw : Minimizer (1/2) K g ω) :
    0 ≤ trial.excess K g (cNN ω) (dNN ω) (cDiag ω) (dDiag ω) := by
  have ht := Seam.SampleXY.lower hw hk hg
  norm_num [Seam.cost,Seam.SampleXY.price,Seam.Terms.atPoint] at ht
  unfold Trial.excess trial
  dsimp
  linarith only [ht]

theorem atom (ha : Accepted OvalJoin.terms OvalJoin.prices)
    (hz : Accepted OvalTip.terms OvalTip.prices)
    (hk : 0 ≤ K) (hk' : K ≤ 1/2000) (hg : 0.255 ≤ g) (hg' : g ≤ 0.305)
    (hw : Minimizer (1/2) K g ω) (hb : Balanced ω) :
    1/5000 ≤ bx ω := by
  have h0 : 0 ≤ g := by linarith only [hg]
  obtain ⟨hc,hd,he,hf⟩ := limits hw.1 hb
  have hm := margin hk hk' hg hg' hc hd he hf
    (start_ok.control ha hw.1 hb) (tip_ok.control hz hw.1 hb)
  have hp := PlaneXY.bound hk (by linarith only [hk']) h0 (by linarith only [hg']) hw hb
  change target.readout (Harmonic.mean (transverseKernel ω))/10000000000 -
    (17110064511885223113/18446744073709551616)*bx ω ≤
      fee.bill K g (cNN ω) (dNN ω) (cDiag ω) (dDiag ω) / 4 + 0.000001 at hp
  rw [trace_eq target hw.1 hb] at hp
  simp only [Window.margin,strip] at hm
  linarith only [hm,hp,energy hk h0 hw]

theorem transverse (ha : Accepted OvalJoin.terms OvalJoin.prices)
    (hz : Accepted OvalTip.terms OvalTip.prices)
    (hk : 0 ≤ K) (hk' : K ≤ 1/2000) (hg : 0.255 ≤ g) (hg' : g ≤ 0.305)
    (hw : Ground (1/2) K g ω) :
    2*(1/5000) ≤ bX ω + bY ω := by
  obtain ⟨ξ,hξ,hb,he⟩ := twirl_physical hw
  rw [← he]
  exact mul_le_mul_of_nonneg_left (atom ha hz hk hk' hg hg' hξ hb) (by norm_num)

end Blue

end Diamond
end FrustratedXXZ
