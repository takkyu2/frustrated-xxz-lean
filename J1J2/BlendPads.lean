module

public import J1J2.BlendDeck
public import J1J2.OvalFloeTipBase
public import J1J2.OvalFloeRootBase
public import J1J2.OvalLakeTipBase
public import J1J2.OvalLakeRootBase
public import J1J2.OvalGulfTipBase
public import J1J2.OvalGulfRootBase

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

set_option maxRecDepth 24000
set_option maxHeartbeats 45000000
set_option Elab.async false

theorem checkFloeTip :
    stampFloeTip.t.Checks stampFloeTip.q OvalFloeTip.terms OvalFloeTip.prices := by
  constructor <;> decide +kernel

theorem checkFloeRoot :
    stampFloeRoot.t.Checks stampFloeRoot.q OvalFloeRoot.terms OvalFloeRoot.prices := by
  constructor <;> decide +kernel

theorem checkLakeTip :
    stampLakeTip.t.Checks stampLakeTip.q OvalLakeTip.terms OvalLakeTip.prices := by
  constructor <;> decide +kernel

theorem checkLakeRoot :
    stampLakeRoot.t.Checks stampLakeRoot.q OvalLakeRoot.terms OvalLakeRoot.prices := by
  constructor <;> decide +kernel

theorem checkGulfTip :
    stampGulfTip.t.Checks stampGulfTip.q OvalGulfTip.terms OvalGulfTip.prices := by
  constructor <;> decide +kernel

theorem checkGulfRoot :
    stampGulfRoot.t.Checks stampGulfRoot.q OvalGulfRoot.terms OvalGulfRoot.prices := by
  constructor <;> decide +kernel

end Chart

end Blend
end FrustratedXXZ
