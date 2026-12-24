module

public import J1J2.DiamondUpper
public import J1J2.Periodic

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


theorem periodic_rate (hk : 0 ≤ K) (hk' : K ≤ 1/2000) (hg : 0.255 ≤ g) (hg' : g ≤ 0.305)
    (hw : Periodic (1/2) K g ω) :
    bX ω = bY ω ∧ rate K g ≤ bX ω :=
  hw.order (by norm_num) hk (by linarith only [hg]) (by linarith only [hg'])
    (fun _ => transverse_rate hk hk' hg hg')

theorem tip_ground (hw : Ground (1/2) 0 (61/200) ω) : 23/10000 ≤ bX ω + bY ω := by
  have h := transverse_rate (by norm_num) (by norm_num) (by norm_num) (by norm_num) hw
  unfold rate at h
  linarith only [h]

theorem tip_periodic (hw : Periodic (1/2) 0 (61/200) ω) :
    bX ω = bY ω ∧ 23/20000 ≤ bX ω := by
  obtain ⟨he,h⟩ := periodic_rate (by norm_num) (by norm_num) (by norm_num) (by norm_num) hw
  unfold rate at h
  exact ⟨he, by linarith only [h]⟩

end Blue

end Diamond
end FrustratedXXZ
