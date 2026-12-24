module

public import J1J2.PacketCurve

/- Generated with scripts/controls.py. -/
@[expose] public section
noncomputable section
namespace FrustratedXXZ.Packet

structure Walls (c d e f Q : ℝ) : Prop where
  r0 : 5.9075364*c+0.2133303*d-1.7044812*e+0.0471905*f-1*Q ≤ 0.6170109
  r1 : 4.559489*c+0.5021029*d-1.1349353*e-0.0303731*f-1*Q ≤ 0.5093737
  r2 : 3.660489*c+0.6942811*d-0.7344193*e-0.0530555*f-1*Q ≤ 0.4432522
  r3 : 3.1682206*c+0.8204579*d-0.4602477*e-0.0376295*f-1*Q ≤ 0.4167889
  r4 : 2.8211457*c+0.8895416*d-0.24*e-1*Q ≤ 0.4011651
  r5 : 2.6462757*c+0.4735918*d-0.24*e-1*Q ≤ 0.3361713
  axial : 2*c+d ≤ 1143/3200
  antipodal : 2*c-d ≤ 1/4
  diag : 2*e-f ≤ 1143/3200
  tilted : 2*e+f ≤ 1/4
  vert : 2*d-1/4 ≤ f
  cap : Quad.Bounded c d e f
  side : |Q| ≤ 0.1

variable {c d e f Q x : ℝ}

set_option maxHeartbeats 5000000 in
theorem Walls.base (h : Walls c d e f Q) (hx : 0 ≤ x) (hu : x ≤ 1) :
    0 ≤ curve c d e f Q (0) 0 x := by
  have hn : 0 ≤ 1-x := sub_nonneg.mpr hu
  have h0 : (0:ℝ) ≤ -3.8821007*c-0.2645295*d+0.2976*e+1.24*Q+0.51616614433 := by
    linarith only [h.antipodal,abs_le.mp h.cap.hf,abs_le.mp h.side,h.r0,h.r5]
  have h1 : (0:ℝ) ≤ -24.9999010075*c-2.6817738395*d+2.0208*e+8.42*Q+3.368309573433 := by
    linarith only [h.axial,h.antipodal,h.r5]
  have h2 : (0:ℝ) ≤ -67.4203945375*c-9.8761171975*d+5.64*e+23.5*Q+9.18922282250105 := by
    linarith only [h.axial,h.antipodal,h.r5]
  have h3 : (0:ℝ) ≤ -97.324582075*c-18.135527395*d+8.304*e+34.6*Q+13.4060206077779 := by
    linarith only [h.axial,h.antipodal,h.r5]
  have h4 : (0:ℝ) ≤ -79.218878575*c-17.999674895*d+6.816*e+28.4*Q+11.0233284577074 := by
    linarith only [h.axial,h.r4,h.r5]
  have h5 : (0:ℝ) ≤ -34.4386882375*c-9.2755441975*d+2.9616*e+12.34*Q+4.8409353809003 := by
    linarith only [h.axial,h.r4,h.r5]
  have h6 : (0:ℝ) ≤ -6.2417975075*c-1.9525238395*d+0.5328*e+2.22*Q+0.88654813757275 := by
    linarith only [abs_le.mp h.cap.hf,abs_le.mp h.side,h.r3,h.r4,h.r5]
  unfold curve freePart gain gauge payment ceiling excess Trial.Double.low
  linear_combination
    (x^0*(1-x)^6) * h0 +
    (x^1*(1-x)^5) * h1 +
    (x^2*(1-x)^4) * h2 +
    (x^3*(1-x)^3) * h3 +
    (x^4*(1-x)^2) * h4 +
    (x^5*(1-x)^1) * h5 +
    (x^6*(1-x)^0) * h6

set_option maxHeartbeats 5000000 in
theorem Walls.mid (h : Walls c d e f Q) (hx : 0 ≤ x) (hu : x ≤ 1) :
    0 ≤ curve c d e f Q (1/2) 0 x := by
  have hn : 0 ≤ 1-x := sub_nonneg.mpr hu
  have h0 : (0:ℝ) ≤ -3.8616087334*c-0.201571479*d+0.7212043833*e-0.0291356744*f+0.94488*Q+0.4588312026744 := by
    linarith only [h.antipodal,h.tilted,abs_le.mp h.side,h.r0,h.r5]
  have h1 : (0:ℝ) ≤ -24.913914299315*c-2.312329351699*d+4.371263431916*e-0.0215422880995*f+6.64916*Q+3.038505098958016 := by
    linarith only [h.axial,h.antipodal,h.r0,h.r1,h.r5]
  have h2 : (0:ℝ) ≤ -67.285732530385*c-9.019216114321*d+10.913581838764*e+0.2843401820895*f+19.31884*Q+8.4283533594823391 := by
    linarith only [h.axial,h.antipodal,h.diag,h.r1,h.r5]
  have h3 : (0:ℝ) ≤ -97.231596636765*c-17.151910862269*d+14.274318757796*e+0.7206239263655*f+29.73036*Q+12.5268725526982232 := by
    linarith only [h.axial,h.diag,h.r1,h.r2,h.r5]
  have h4 : (0:ℝ) ≤ -79.195406720135*c-17.440157232871*d+10.219723810464*e+0.6516917010645*f+25.59644*Q+10.5150476397930581 := by
    linarith only [h.axial,h.vert,h.r2,h.r3,h.r5]
  have h5 : (0:ℝ) ≤ -34.43903455534*c-9.149228451724*d+3.741727842816*e+0.207814570488*f+11.70064*Q+4.723402687866308 := by
    linarith only [h.axial,h.vert,h.r3,h.r4,h.r5]
  have h6 : (0:ℝ) ≤ -6.2417975075*c-1.9525238395*d+0.5328*e+2.22*Q+0.88654813757275 := by
    linarith only [abs_le.mp h.cap.hf,abs_le.mp h.side,h.r3,h.r4,h.r5]
  unfold curve freePart gain gauge payment ceiling excess Trial.Double.low
  linear_combination
    (x^0*(1-x)^6) * h0 +
    (x^1*(1-x)^5) * h1 +
    (x^2*(1-x)^4) * h2 +
    (x^3*(1-x)^3) * h3 +
    (x^4*(1-x)^2) * h4 +
    (x^5*(1-x)^1) * h5 +
    (x^6*(1-x)^0) * h6

set_option maxHeartbeats 5000000 in
theorem Walls.high (h : Walls c d e f Q) (hx : 0 ≤ x) (hu : x ≤ 1) :
    0 ≤ curve c d e f Q (1) 1 x := by
  have hn : 0 ≤ 1-x := sub_nonneg.mpr hu
  have h0 : (0:ℝ) ≤ -3.8411167668*c-0.138613458*d+1.1041496240984*e-0.0305341867712*f+0.64976*Q+0.401906591174392 := by
    linarith only [h.axial,h.antipodal,h.r0,h.r1,h.r5]
  have h1 : (0:ℝ) ≤ -24.82792759113*c-1.942884863898*d+6.555459144089568*e+0.059798657562924*f+4.87832*Q+2.711162939108768 := by
    linarith only [h.diag,h.vert,abs_le.mp h.cap.hf,h.r0,h.r1]
  have h2 : (0:ℝ) ≤ -67.15107052327*c-8.162315031142*d+15.936173190643904*e+0.703845699731772*f+15.13768*Q+7.6729557809647022 := by
    linarith only [h.axial,h.diag,h.vert,h.r1,h.r2]
  have h3 : (0:ℝ) ≤ -97.13861119853*c-16.168294329538*d+20.079416862224704*e+1.513007136468472*f+24.86072*Q+11.6530589564119544 := by
    linarith only [h.axial,h.diag,h.r1,h.r2,h.r5]
  have h4 : (0:ℝ) ≤ -79.17193486527*c-16.880639570742*d+13.583608877203968*e+1.315123422046824*f+22.79288*Q+10.0086926923524442 := by
    linarith only [h.axial,h.vert,h.r2,h.r3,h.r5]
  have h5 : (0:ℝ) ≤ -34.43938087318*c-9.022912705948*d+4.521855685632*e+0.415629140976*f+11.06128*Q+4.605869994832316 := by
    linarith only [h.axial,h.vert,h.r3,h.r4,h.r5]
  have h6 : (0:ℝ) ≤ -6.2417975075*c-1.9525238395*d+0.5328*e+2.22*Q+0.88654813757275 := by
    linarith only [abs_le.mp h.cap.hf,abs_le.mp h.side,h.r3,h.r4,h.r5]
  unfold curve freePart gain gauge payment ceiling excess Trial.Double.low
  linear_combination
    (x^0*(1-x)^6) * h0 +
    (x^1*(1-x)^5) * h1 +
    (x^2*(1-x)^4) * h2 +
    (x^3*(1-x)^3) * h3 +
    (x^4*(1-x)^2) * h4 +
    (x^5*(1-x)^1) * h5 +
    (x^6*(1-x)^0) * h6

end FrustratedXXZ.Packet
