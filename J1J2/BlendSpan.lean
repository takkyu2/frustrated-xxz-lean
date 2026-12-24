module

public import J1J2.BlendLinks

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Blend

variable {I : Type} [Fintype I] {K g c d e f : ℝ} {ω : State}

open Diamond Stencil TorusFee

namespace Chart

/-- Bundle of the two supporting endpoint certificates at each of the ten anisotropy knots η. -/
structure Proofs : Prop where
  hTip : stampTip.BaseBound
  hJoin : stampJoin.BaseBound
  hFloeTip : stampFloeTip.BaseBound
  hFloeRoot : stampFloeRoot.BaseBound
  hLakeTip : stampLakeTip.BaseBound
  hLakeRoot : stampLakeRoot.BaseBound
  hGulfTip : stampGulfTip.BaseBound
  hGulfRoot : stampGulfRoot.BaseBound
  hOutTip : StoneOutTip.ticket.BaseBound
  hOutRoot : StoneOutRoot.ticket.BaseBound
  hGlenTip : StoneGlenTip.ticket.BaseBound
  hGlenRoot : StoneGlenRoot.ticket.BaseBound
  hPlainTip : StonePlainTip.ticket.BaseBound
  hPlainRoot : StonePlainRoot.ticket.BaseBound
  hHillTip : StoneHillTip.ticket.BaseBound
  hSeaBase : StoneSeaBase.ticket.BaseBound
  hSeaCrest : StoneSeaCrest.ticket.BaseBound
  hSlopeRoot : StoneSlopeRoot.ticket.BaseBound
  hRidge : StoneRidge.ticket.BaseBound
  hRidgeRoot : StoneRidgeRoot.ticket.BaseBound

theorem span (h : Proofs) : side0.Bridge side9 := by
  have s0 := side0_valid h.hTip h.hJoin
  have s1 := side1_valid h.hFloeTip h.hFloeRoot
  have s2 := side2_valid h.hLakeTip h.hLakeRoot
  have s3 := side3_valid h.hGulfTip h.hGulfRoot
  have s4 := side4_valid h.hOutTip h.hOutRoot
  have s5 := side5_valid h.hGlenTip h.hGlenRoot
  have s6 := side6_valid h.hPlainTip h.hPlainRoot
  have s7 := side7_valid h.hHillTip h.hSeaBase
  have s8 := side8_valid h.hSeaCrest h.hSlopeRoot
  have s9 := side9_valid h.hRidge h.hRidgeRoot
  intro K g ω
  exact Edge.Bridge.join (link0 s0 s1) <|
    Edge.Bridge.join (link1 s1 s2) <|
    Edge.Bridge.join (link2 s2 s3) <|
    Edge.Bridge.join (link3 s3 s4) <|
    Edge.Bridge.join (link4 s4 s5) <|
    Edge.Bridge.join (link5 s5 s6) <|
    Edge.Bridge.join (link6 s6 s7) <|
    Edge.Bridge.join (link7 s7 s8) <|
    link8 s8 s9

theorem cover (h : Proofs) (hk : 0 ≤ K) (hu : K ≤ 19/25) (hg : 0 ≤ g)
    (hv : g ≤ frontier K) (hw : Ground (1/2) K g ω) : 2*(1/5000) ≤ bX ω + bY ω := by
  refine span h ?_ ?_ hk hu hg hv hw
  · norm_num [side0,zone,Edge.coord]
    exact hk
  · norm_num [side9,zone,Edge.coord]
    linarith only [hu]

theorem boxes (h : Proofs) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L in atTop, Even (L+3) → ∀ K g, 0 ≤ K → K ≤ 19/25 → 0 ≤ g → g ≤ frontier K →
      ∀ ψ : Wave (Site L), TorusGround (1/2) K g ψ →
        TorusWindow.magnet false ψ = TorusWindow.magnetY ψ ∧
        1/5000-ε ≤ TorusWindow.magnet false ψ := by
  have ht := TorusWindow.compact_x Blend.compact
    (fun _ p => ⟨p.1,p.2.2.1,(Blend.range p.1 p.2.2.2).trans_lt (by norm_num)⟩)
    (β:=1/5000) (fun _ p _ hw => cover h p.1 p.2.1 p.2.2.1 p.2.2.2 hw) he
  filter_upwards [ht] with L hL ha K g hl hu hg hv
  exact hL ha (K,g) ⟨hl,hu,hg,hv⟩

end Chart

end Blend
end FrustratedXXZ
