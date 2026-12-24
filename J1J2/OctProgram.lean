module

public import J1J2.OctPrice
public import J1J2.BathInput

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Octet

open Sector

variable {ω : State} {K g c d e f Q x : ℝ}

open TorusFee

theorem program {l0 l1 l2 l3 : List (Link 8)} {s0 s1 s2 s3 : Sheet}
    (a0 : Accepted l0 s0) (r0 : Record l0 s0 49038403 2221875 (-13647944) 426220 5220550)
    (a1 : Accepted l1 s1) (r1 : Record l1 s1 35389295 4789372 (-7966106) (-206761) 4091891)
    (a2 : Accepted l2 s2) (r2 : Record l2 s2 23909852 7538153 (-2500000) 0 3354156)
    (a3 : Accepted l3 s3) (r3 : Record l3 s3 22367687 4520097 (-2500000) 0 2832932)
    (hw : TI ω) (hb : Balanced ω) :
    Walls (cNN ω) (dNN ω) (cDiag ω) (dDiag ω) (far (transverseKernel ω)) := by
  refine ⟨?_,?_,?_,?_,cluster_ti hw,?_,cluster_tilt hw,transverse_tilt hw,hb.diagonal hw,
    z_diagonal hw,Quad.bounded hw hb,far_cap hw⟩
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
  have he (a : Bool) := (joint_bounds hw (step_ne a)).2.2
  unfold cNN dNN axialMean zPair
  linarith only [he false,he true]

end Octet
end FrustratedXXZ
