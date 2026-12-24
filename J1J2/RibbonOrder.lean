module

public import J1J2.RibbonJoin
public import J1J2.OvalTip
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
namespace Ribbon

variable {ω : State} {K g c d e f Q x : ℝ}

open Blue

set_option maxRecDepth 24000 in
set_option maxHeartbeats 45000000 in
theorem last_coefficients : Blue.tip.Checks target OvalTip.terms OvalTip.prices := by
  constructor <;> decide +kernel

theorem pressure (hk : 0 ≤ K) (hg : 0 ≤ g) (hw : Minimizer (1/2) K g ω) :
    0 ≤ trial.excess K g (cNN ω) (dNN ω) (cDiag ω) (dDiag ω) := by
  have ht := Seam.SampleXY.lower hw hk hg
  norm_num [Seam.cost,Seam.SampleXY.price,Seam.Terms.atPoint] at ht
  unfold Trial.excess Blue.trial
  dsimp
  linarith only [ht]

theorem allowance (hk : 0 ≤ K) (hu : K ≤ 1/2000) (hg : 0 ≤ g) (hv : g ≤ 61/200)
    (hw : Minimizer (1/2) K g ω) (hb : Balanced ω) :
    0 ≤ credit K g (cNN ω) (dNN ω) (cDiag ω) (dDiag ω)
      (tail target (transverseKernel ω)) := by
  obtain ⟨hc,hd,he,hf⟩ := limits hw.1 hb
  have ha := left hk hu hc hd (support hw.1 hb)
  have hz := right hk hu hc hd he hf (last_coefficients.control OvalTip.checked hw.1 hb)
  have hm := pressure hk hg hw
  obtain ⟨t,hl,ht,rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ g = 0.305*t :=
    ⟨g/0.305, div_nonneg hg (by norm_num), (div_le_one (by norm_num)).mpr
      (by linarith only [hv]), by ring⟩
  exact combine hl ht hk hu he hf ha hz hm

theorem atom (hk : 0 ≤ K) (hu : K ≤ 1/2000) (hg : 0 ≤ g) (hv : g ≤ 61/200)
    (hw : Minimizer (1/2) K g ω) (hb : Balanced ω) :
    density K ≤ bx ω := by
  have ha := allowance hk hu hg hv hw hb
  have hp := PlaneXY.bound hk (by linarith only [hu]) hg (by linarith only [hv]) hw hb
  change target.readout (Harmonic.mean (transverseKernel ω))/10000000000 -
    (17110064511885223113/18446744073709551616)*bx ω ≤
      Blue.fee.bill K g (cNN ω) (dNN ω) (cDiag ω) (dDiag ω) / 4 + 0.000001 at hp
  rw [trace_eq target hw.1 hb] at hp
  unfold credit at ha
  linarith only [ha,hp]

theorem order (hk : 0 ≤ K) (hu : K ≤ 1/2000) (hg : 0 ≤ g) (hv : g ≤ 61/200)
    (hw : Ground (1/2) K g ω) :
    2*density K ≤ bX ω + bY ω := by
  obtain ⟨ξ,hξ,hb,ht⟩ := twirl_physical hw
  rw [← ht]
  exact mul_le_mul_of_nonneg_left (atom hk hu hg hv hξ hb) (by norm_num)

end Ribbon
end Diamond
end FrustratedXXZ
