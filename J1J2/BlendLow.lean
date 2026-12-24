module

public import J1J2.BlendPads
public import J1J2.Diamond
public import J1J2.OvalFloeTip
public import J1J2.OvalFloeRoot
public import J1J2.OvalLakeTip
public import J1J2.OvalLakeRoot
public import J1J2.OvalGulfTip
public import J1J2.OvalGulfRoot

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

theorem lowTip : stampTip.BaseBound := by
  refine plain (s:=stampTip) ?_ Blue.tip_ok OvalTip.checked
  intro K g ω hk hu hg hv hw hb
  exact PlaneXY.bound hk hu hg hv hw hb

theorem lowJoin : stampJoin.BaseBound := by
  refine plain (s:=stampJoin) ?_ Blue.start_ok OvalJoin.checked
  intro K g ω hk hu hg hv hw hb
  exact PlaneXY.bound hk hu hg hv hw hb

theorem lowFloeTip : stampFloeTip.BaseBound := by
  refine plain (s:=stampFloeTip) ?_ checkFloeTip OvalFloeTip.checked
  intro K g ω hk hu hg hv hw hb
  exact PlaneXY.bound hk hu hg hv hw hb

theorem lowFloeRoot : stampFloeRoot.BaseBound := by
  refine plain (s:=stampFloeRoot) ?_ checkFloeRoot OvalFloeRoot.checked
  intro K g ω hk hu hg hv hw hb
  exact PlaneXY.bound hk hu hg hv hw hb

theorem lowLakeTip : stampLakeTip.BaseBound := by
  refine plain (s:=stampLakeTip) ?_ checkLakeTip OvalLakeTip.checked
  intro K g ω hk hu hg hv hw hb
  exact PlaneXY.bound hk hu hg hv hw hb

theorem lowLakeRoot : stampLakeRoot.BaseBound := by
  refine plain (s:=stampLakeRoot) ?_ checkLakeRoot OvalLakeRoot.checked
  intro K g ω hk hu hg hv hw hb
  exact PlaneXY.bound hk hu hg hv hw hb

theorem lowGulfTip : stampGulfTip.BaseBound := by
  refine plain (s:=stampGulfTip) ?_ checkGulfTip OvalGulfTip.checked
  intro K g ω hk hu hg hv hw hb
  exact PlaneXY.bound hk hu hg hv hw hb

theorem lowGulfRoot : stampGulfRoot.BaseBound := by
  refine plain (s:=stampGulfRoot) ?_ checkGulfRoot OvalGulfRoot.checked
  intro K g ω hk hu hg hv hw hb
  exact PlaneXY.bound hk hu hg hv hw hb

end Chart

end Blend
end FrustratedXXZ
