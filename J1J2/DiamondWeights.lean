module

public import J1J2.DiamondStrip
public import J1J2.OvalJoinBase
public import J1J2.OvalTipBase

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


set_option maxRecDepth 24000
set_option maxHeartbeats 45000000
set_option Elab.async false

theorem tip_ok : tip.Checks target OvalTip.terms OvalTip.prices := by
  constructor <;> decide +kernel

theorem start_ok : start.Checks target OvalJoin.terms OvalJoin.prices := by
  constructor <;> decide +kernel

end Blue

end Diamond
end FrustratedXXZ
