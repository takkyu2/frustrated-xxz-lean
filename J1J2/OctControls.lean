module

public import J1J2.OctCurve

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Octet

open Sector

variable {ω : State} {K g c d e f Q x : ℝ}

structure Walls (c d e f Q : ℝ) : Prop where
  start : 4.9038403*c+0.2221875*d-1.3647944*e+0.042622*f-Q ≤ 0.522055
  middle : 3.5389295*c+0.4789372*d-0.7966106*e-0.0206761*f-Q ≤ 0.4091891
  tip : 2.3909852*c+0.7538153*d-0.25*e-Q ≤ 0.3354156
  baseLine : 2.2367687*c+0.4520097*d-0.25*e-Q ≤ 0.2832932
  axial : 2*c+d ≤ 1143/3200
  antipodal : 2*c-d ≤ 1/4
  diag : 2*e-f ≤ 1143/3200
  tilted : 2*e+f ≤ 1/4
  tr : 2*c-1/4 ≤ e
  vert : 2*d-1/4 ≤ f
  cap : Quad.Bounded c d e f
  side : |Q| ≤ 11/128

set_option maxHeartbeats 6000000 in
theorem Walls.base (h : Walls c d e f Q) :
    Quad.Controls (curve c d e f Q 0 0) := by
  unfold Quad.Controls curve freePart gain payment gauge ceiling Quad.excess Quad.trial
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    linarith only [h.start,h.middle,h.tip,h.baseLine,abs_le.mp h.side,h.axial,h.antipodal,h.diag,h.tilted,h.tr,h.vert,
      abs_le.mp h.cap.hc,abs_le.mp h.cap.hd,abs_le.mp h.cap.he,abs_le.mp h.cap.hf]

set_option maxHeartbeats 6000000 in
theorem Walls.mid (h : Walls c d e f Q) :
    Quad.Controls (curve c d e f Q (1/2) 0) := by
  unfold Quad.Controls curve freePart gain payment gauge ceiling Quad.excess Quad.trial
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    linarith only [h.start,h.middle,h.tip,h.baseLine,abs_le.mp h.side,h.axial,h.antipodal,h.diag,h.tilted,h.tr,h.vert,
      abs_le.mp h.cap.hc,abs_le.mp h.cap.hd,abs_le.mp h.cap.he,abs_le.mp h.cap.hf]

set_option maxHeartbeats 6000000 in
theorem Walls.high (h : Walls c d e f Q) :
    Quad.Controls (curve c d e f Q 1 1) := by
  unfold Quad.Controls curve freePart gain payment gauge ceiling Quad.excess Quad.trial
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    linarith only [h.start,h.middle,h.tip,h.baseLine,abs_le.mp h.side,h.axial,h.antipodal,h.diag,h.tilted,h.tr,h.vert,
      abs_le.mp h.cap.hc,abs_le.mp h.cap.hd,abs_le.mp h.cap.he,abs_le.mp h.cap.hf]

end Octet
end FrustratedXXZ
