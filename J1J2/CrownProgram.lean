module

public import J1J2.CrownPrice
public import J1J2.BathInput

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Crown

open TorusFee Sector

variable {ω : State} {K g r c d e f x y Q : ℝ}

theorem program {l0 l1 l2 l3 l4 l5 : List (Link 12)} {s0 s1 s2 s3 s4 s5 : Fold.Prices}
    (a0 : Accepted l0 s0) (r0 : Record l0 s0 32640560465 855053192 (-9309004359) 201951824 3375630273)
    (a1 : Accepted l1 s1) (r1 : Record l1 s1 14226010092 588106124 (-771751935) (-1) 1680885735)
    (a2 : Accepted l2 s2) (r2 : Record l2 s2 28779725012 1990983151 (-7497677788) (-115047745) 3102617164)
    (a3 : Accepted l3 s3) (r3 : Record l3 s3 22170861251 3804533561 (-4401689308) (-417547014) 2638319676)
    (a4 : Accepted l4 s4) (r4 : Record l4 s4 17593850459 4738885906 (-2121304430) (-282303444) 2323652930)
    (a5 : Accepted l5 s5) (r5 : Record l5 s5 15958122374 5551994190 (-771751937) 0 2320233150)
    (hw : TI ω) (hb : Balanced ω) :
    Walls (cNN ω) (dNN ω) (cDiag ω) (dDiag ω) (distant (transverseKernel ω)) := by
  refine ⟨?_,?_,?_,?_,?_,?_,cluster_ti hw,?_,cluster_tilt hw,transverse_tilt hw,hb.diagonal hw,
    z_diagonal hw,Quad.bounded hw hb,distant_cap hw⟩
  · have h := r0.cost a0 hw hb
    norm_num [scale] at h
    linarith only [h]
  · have h := r1.cost a1 hw hb
    norm_num [scale] at h
    linarith only [h]
  · have h := r2.cost a2 hw hb
    norm_num [scale] at h
    linarith only [h]
  · have h := r3.cost a3 hw hb
    norm_num [scale] at h
    linarith only [h]
  · have h := r4.cost a4 hw hb
    norm_num [scale] at h
    linarith only [h]
  · have h := r5.cost a5 hw hb
    norm_num [scale] at h
    linarith only [h]
  have he (a : Bool) := (joint_bounds hw (step_ne a)).2.2
  unfold cNN dNN axialMean zPair
  linarith only [he false,he true]

end Crown
end FrustratedXXZ
