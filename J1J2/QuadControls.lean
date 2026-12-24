module

public import J1J2.QuadCurve

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Quad

open TorusFee

variable {ω : State} {c d e f K g r X Y Z x : ℝ}

/-- Local linear inequalities on the four short-distance correlations (c, d, e, f) for the rotated cross. -/
structure Walls (c d e f : ℝ) : Prop where
  outer : 1.500452*c+0.2675*d-0.560071*e+0.030812*f ≤ 0.1831225
  middle : 1.411404*c+0.441684*d-0.350638*e ≤ 0.19751
  inner : 1.525728*c+0.577358*d-0.249999*e ≤ 0.23298775
  axial : 2*c+d ≤ 1143/3200
  antipodal : 2*c-d ≤ 1/4
  diag : 2*e-f ≤ 1143/3200
  tilted : 2*e+f ≤ 1/4
  tr : 2*c-1/4 ≤ e
  vert : 2*d-1/4 ≤ f
  cap : Bounded c d e f

set_option maxHeartbeats 6000000 in
theorem Walls.base (h : Walls c d e f) :
    Controls (curve c d e f 0 0) := by
  unfold Controls curve freePart gain payment gauge ceiling excess trial
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    linarith only [h.outer,h.middle,h.inner,h.axial,h.antipodal,h.diag,h.tilted,h.tr,h.vert,
      abs_le.mp h.cap.hc,abs_le.mp h.cap.hd,abs_le.mp h.cap.he,abs_le.mp h.cap.hf]

set_option maxHeartbeats 6000000 in
theorem Walls.mid (h : Walls c d e f) :
    Controls (curve c d e f (1/2) 0) := by
  unfold Controls curve freePart gain payment gauge ceiling excess trial
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    linarith only [h.outer,h.middle,h.inner,h.axial,h.antipodal,h.diag,h.tilted,h.tr,h.vert,
      abs_le.mp h.cap.hc,abs_le.mp h.cap.hd,abs_le.mp h.cap.he,abs_le.mp h.cap.hf]

set_option maxHeartbeats 6000000 in
theorem Walls.high (h : Walls c d e f) :
    Controls (curve c d e f 1 1) := by
  unfold Controls curve freePart gain payment gauge ceiling excess trial
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    linarith only [h.outer,h.middle,h.inner,h.axial,h.antipodal,h.diag,h.tilted,h.tr,h.vert,
      abs_le.mp h.cap.hc,abs_le.mp h.cap.hd,abs_le.mp h.cap.he,abs_le.mp h.cap.hf]

end Quad
end FrustratedXXZ
