module

public import J1J2.PacketPrice
public import J1J2.BathInput

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Packet

open TorusFee Sector

variable {ω : State} {K g r c d e f x y Q : ℝ}

theorem program {l0 l1 l2 l3 l4 l5 : List (Link 8)} {s0 s1 s2 s3 s4 s5 : Sheet}
    (a0 : Accepted l0 s0) (r0 : Record l0 s0 59075364 2133303 (-17044812) 471905 6170109)
    (a1 : Accepted l1 s1) (r1 : Record l1 s1 45594890 5021029 (-11349353) (-303731) 5093737)
    (a2 : Accepted l2 s2) (r2 : Record l2 s2 36604890 6942811 (-7344193) (-530555) 4432522)
    (a3 : Accepted l3 s3) (r3 : Record l3 s3 31682206 8204579 (-4602477) (-376295) 4167889)
    (a4 : Accepted l4 s4) (r4 : Record l4 s4 28211457 8895416 (-2400000) 0 4011651)
    (a5 : Accepted l5 s5) (r5 : Record l5 s5 26462757 4735918 (-2400000) 0 3361713)
    (hw : TI ω) (hb : Balanced ω) :
    Walls (cNN ω) (dNN ω) (cDiag ω) (dDiag ω) (distant (transverseKernel ω)) := by
  refine ⟨?_,?_,?_,?_,?_,?_,cluster_ti hw,?_,cluster_tilt hw,transverse_tilt hw,
    z_diagonal hw,Quad.bounded hw hb,distant_cap hw⟩
  · have h := r0.cost a0 hw hb
    norm_num at h
    linarith only [h]
  · have h := r1.cost a1 hw hb
    norm_num at h
    linarith only [h]
  · have h := r2.cost a2 hw hb
    norm_num at h
    linarith only [h]
  · have h := r3.cost a3 hw hb
    norm_num at h
    linarith only [h]
  · have h := r4.cost a4 hw hb
    norm_num at h
    linarith only [h]
  · have h := r5.cost a5 hw hb
    norm_num at h
    linarith only [h]
  have he (a : Bool) := (joint_bounds hw (step_ne a)).2.2
  unfold cNN dNN axialMean zPair
  linarith only [he false,he true]

end Packet
end FrustratedXXZ
