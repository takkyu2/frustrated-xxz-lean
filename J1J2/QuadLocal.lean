module

public import J1J2.QuadPrice
public import J1J2.BathInput
public import J1J2.TurnCost

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Quad

open TorusFee

variable {ω : State} {c d e f K g r X Y Z x : ℝ}

open Turn

def table0 : Tariff := ⟨38212,47769,30812,382500,95763,42450,258607,91381,16624,17954,2556325⟩
def table1 : Tariff := ⟨111374,54734,0,239957,111621,21661,128720,58956,6953,24361,2110398⟩
def table2 : Tariff := ⟨153683,67498,0,216589,120806,15984,88385,42765,4723,28516,2130320⟩

theorem program {u v w : ℕ → ℕ} (ha : Verified table0 u)
    (ht : Verified table1 v) (hi : Verified table2 w)
    (hw : TI ω) (hb : Balanced ω) : Walls (cNN ω) (dNN ω) (cDiag ω) (dDiag ω) := by
  refine ⟨?_,?_,?_,cluster_ti hw,?_,cluster_tilt hw,transverse_tilt hw,hb.diagonal hw,
    z_diagonal hw,bounded hw hb⟩
  · have h := ha.cost hw hb
    norm_num [table0,Tariff.ax,Tariff.dg,Tariff.hop] at h
    linarith only [h]
  · have h := ht.cost hw hb
    norm_num [table1,Tariff.ax,Tariff.dg,Tariff.hop] at h
    linarith only [h]
  · have h := hi.cost hw hb
    norm_num [table2,Tariff.ax,Tariff.dg,Tariff.hop] at h
    linarith only [h]
  have he (a : Bool) := (joint_bounds hw (step_ne a)).2.2
  unfold cNN dNN axialMean zPair
  linarith only [he false,he true]

end Quad
end FrustratedXXZ
