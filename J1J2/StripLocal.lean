module

public import J1J2.StripWindow
public import J1J2.TurnCost

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Strip

variable {ω : State} {c d e f K g X Z t a : ℝ}

open Turn

def lowTable : Tariff := ⟨83278,51611,35980,300493,124336,24435,147252,79463,5332,24567,2412600⟩
def highTable : Tariff := ⟨83700,51400,52220,284200,127658,34084,126440,90003,7886,21982,2431200⟩

theorem program {u v : ℕ → ℕ} (hl : Verified lowTable u) (hh : Verified highTable v)
    (hw : TI ω) (hb : Balanced ω) : Local (cNN ω) (dNN ω) (cDiag ω) (dDiag ω) := by
  refine ⟨?_,?_,cluster_ti hw,?_,cluster_tilt hw,transverse_tilt hw,hb.diagonal hw,
    z_diagonal hw,by linarith only [(abs_le.mp (z_diag_cap hw)).1]⟩
  · have ha := hl.cost hw hb
    norm_num [lowTable,Tariff.ax,Tariff.dg,Tariff.hop] at ha
    linarith only [ha]
  · have ha := hh.cost hw hb
    norm_num [highTable,Tariff.ax,Tariff.dg,Tariff.hop] at ha
    linarith only [ha]
  have he (a : Bool) := (joint_bounds hw (step_ne a)).2.2
  unfold cNN dNN axialMean zPair
  linarith only [he false,he true]

end Strip
end FrustratedXXZ
