module

public import J1J2.CrownCurve

/- Generated with scripts/crown_controls.py. -/
@[expose] public section
noncomputable section
namespace FrustratedXXZ.Crown

structure Walls (c d e f Q : ℝ) : Prop where
  r0 : 7.59972270228900015354156494140625*c+0.19908258505165576934814453125*d-2.16742147668264806270599365234375*e+0.0470205731689929962158203125*f-1*Q ≤ 0.78595016920007765293121337890625
  r1 : 3.312251086346805095672607421875*c+0.136929127387702465057373046875*d-0.17968749976716935634613037109375*e-0.00000000023283064365386962890625*f-1*Q ≤ 0.39136170758865773677825927734375
  r2 : 6.700801898725330829620361328125*c+0.46356188855133950710296630859375*d-1.745689145289361476898193359375*e-0.02678664051927626132965087890625*f-1*Q ≤ 0.722384351305663585662841796875
  r3 : 5.16205589543096721172332763671875*c+0.88581199781037867069244384765625*d-1.024848154745995998382568359375*e-0.0972177400253713130950927734375*f-1*Q ≤ 0.614281668327748775482177734375
  r4 : 4.09638752671889960765838623046875*c+1.1033578556962311267852783203125*d-0.4939046758227050304412841796875*e-0.065728892572224140167236328125*f-1*Q ≤ 0.5410176073201000690460205078125
  r5 : 3.7155399038456380367279052734375*c+1.2926743808202445507049560546875*d-0.17968750023283064365386962890625*e-1*Q ≤ 0.5402213777415454387664794921875
  axial : 2*c+d ≤ 1143/3200
  antipodal : 2*c-d ≤ 1/4
  diag : 2*e-f ≤ 1143/3200
  tilted : 2*e+f ≤ 1/4
  plane : 2*c-1/4 ≤ e
  vert : 2*d-1/4 ≤ f
  cap : Quad.Bounded c d e f
  side : |Q| ≤ 0.134765625

variable {c d e f Q x : ℝ}

set_option maxHeartbeats 5000000 in
theorem Walls.base (h : Walls c d e f Q) (hx : 0 ≤ x) (hu : x ≤ 1) :
    0 ≤ curve c d e f Q (0) 0 x := by
  have hn : 0 ≤ 1-x := sub_nonneg.mpr hu
  have h0 : (0:ℝ) ≤ -4.44246271*c-0.23566516*d+0.21275*e+1.184*Q+0.589483658594015 := by
    linarith only [h.axial,h.antipodal,h.r0,h.r1,abs_le.mp h.cap.he,abs_le.mp h.cap.hf]
  have h1 : (0:ℝ) ≤ -30.2499283108*c-2.9753122173*d+1.486375*e+8.272*Q+4.0850076553838525 := by
    linarith only [h.axial,h.tilted,h.r1,h.r4,h.r5,abs_le.mp h.cap.he,abs_le.mp h.cap.hf]
  have h2 : (0:ℝ) ≤ -84.045578904*c-12.4991482065*d+4.240625*e+23.6*Q+11.5488144600619261 := by
    linarith only [h.axial,h.r1,h.r4,h.r5,abs_le.mp h.cap.he,abs_le.mp h.cap.hf]
  have h3 : (0:ℝ) ≤ -124.531020708*c-24.778130423*d+6.35375*e+35.36*Q+17.3678964953674195 := by
    linarith only [h.axial,h.r1,h.r5,abs_le.mp h.cap.he,abs_le.mp h.cap.hf]
  have h4 : (0:ℝ) ≤ -105.181931158*c-26.187248013*d+5.29*e+29.44*Q+14.88327495960927164 := by
    linarith only [abs_le.mp h.cap.hf,abs_le.mp h.side,h.r1,h.r4,h.r5,abs_le.mp h.cap.he,abs_le.mp h.cap.hf]
  have h5 : (0:ℝ) ≤ -48.358250514*c-14.5741274565*d+2.325875*e+12.944*Q+6.96998194800881668 := by
    linarith only [h.axial,h.r1,h.r5,abs_le.mp h.cap.he,abs_le.mp h.cap.hf]
  have h6 : (0:ℝ) ≤ -9.4692267608*c-3.4055087173*d+0.422625*e+2.352*Q+1.40131302049487594 := by
    linarith only [h.axial,abs_le.mp h.cap.hd,h.r5,abs_le.mp h.cap.he,abs_le.mp h.cap.hf]
  unfold curve freePart gain gauge payment payment2 ceiling excess excess2 anchor ridge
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
  have h0 : (0:ℝ) ≤ -4.42909501811*c-0.17462788356*d+0.762893545945*e-0.028267253525*f+0.877344*Q+0.5239623945746044475 := by
    linarith only [h.axial,h.antipodal,h.tilted,h.r0,h.r1,abs_le.mp h.cap.he,abs_le.mp h.cap.hf]
  have h1 : (0:ℝ) ≤ -30.2001078524928*c-2.6074745655093*d+4.78950181585425*e+0.05321503694535*f+6.353328*Q+3.682515586824493596 := by
    linarith only [h.axial,h.tilted,h.r1,h.r2,h.r3,abs_le.mp h.cap.he,abs_le.mp h.cap.hf]
  have h2 : (0:ℝ) ≤ -83.9855499061152*c-11.6256961182262*d+11.9873684620695*e+0.7000835323769*f+18.910112*Q+10.58512187451995324938 := by
    linarith only [h.axial,h.tilted,h.r1,h.r3,h.r4,abs_le.mp h.cap.he,abs_le.mp h.cap.hf]
  have h3 : (0:ℝ) ≤ -124.5161795452888*c-23.7544273045228*d+15.515641733533*e+1.5156682742236*f+29.735808*Q+16.21910812316002108562 := by
    linarith only [h.axial,h.tilted,h.r1,h.r3,h.r4,abs_le.mp h.cap.he,abs_le.mp h.cap.hf]
  have h4 : (0:ℝ) ≤ -105.1998924524532*c-25.5940338159042*d+10.9052983045495*e+1.3605632033679*f+26.119872*Q+14.18596390995109489376 := by
    linarith only [h.axial,h.diag,h.r1,h.r4,h.r5,abs_le.mp h.cap.he,abs_le.mp h.cap.hf]
  have h5 : (0:ℝ) ≤ -48.3674767396968*c-14.4379646649583*d+3.77304176317675*e+0.48553221340085*f+12.170192*Q+6.79385700525348319382 := by
    linarith only [h.axial,h.diag,h.r1,h.r4,h.r5,abs_le.mp h.cap.he,abs_le.mp h.cap.hf]
  have h6 : (0:ℝ) ≤ -9.4692267608*c-3.4055087173*d+0.422625*e+2.352*Q+1.40131302049487594 := by
    linarith only [h.axial,abs_le.mp h.cap.hd,h.r5,abs_le.mp h.cap.he,abs_le.mp h.cap.hf]
  unfold curve freePart gain gauge payment payment2 ceiling excess excess2 anchor ridge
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
  have h0 : (0:ℝ) ≤ -4.41572732622*c-0.11359060712*d+1.27508766499098*e-0.0272496323981*f+0.570688*Q+0.45873226384883076348 := by
    linarith only [h.antipodal,h.plane,abs_le.mp h.cap.hf,abs_le.mp h.side,h.r0,abs_le.mp h.cap.he,abs_le.mp h.cap.hf]
  have h1 : (0:ℝ) ≤ -30.1502873941856*c-2.2396369137186*d+7.938767191413917*e+0.2154910955259174*f+4.434656*Q+3.28191981890747213264 := by
    linarith only [h.axial,h.vert,h.r0,h.r2,h.r3,abs_le.mp h.cap.he,abs_le.mp h.cap.hf]
  have h2 : (0:ℝ) ≤ -83.9255209082304*c-10.7522440299524*d+19.507424797134991*e+1.5408567069086562*f+14.220224*Q+9.62598646073303362292 := by
    linarith only [h.vert,abs_le.mp h.side,h.r1,h.r2,h.r3,abs_le.mp h.cap.he,abs_le.mp h.cap.hf]
  have h3 : (0:ℝ) ≤ -124.5013383825776*c-22.7307241860456*d+24.535293486756951*e+3.1009258720873202*f+24.111616*Q+15.07510482806654136276 := by
    linarith only [h.axial,h.diag,h.vert,h.r1,h.r3,abs_le.mp h.cap.he,abs_le.mp h.cap.hf]
  have h4 : (0:ℝ) ≤ -105.2178537469064*c-25.0008196188084*d+16.489131742398397*e+2.7298022352043814*f+22.799744*Q+13.49050662825187655504 := by
    linarith only [h.axial,h.vert,h.r1,h.r3,h.r4,abs_le.mp h.cap.he,abs_le.mp h.cap.hf]
  have h5 : (0:ℝ) ≤ -48.3767029653936*c-14.3018018734166*d+5.2202085263535*e+0.9710644268017*f+11.396384*Q+6.61773206249814970764 := by
    linarith only [h.axial,h.diag,h.vert,h.r4,h.r5,abs_le.mp h.cap.he,abs_le.mp h.cap.hf]
  have h6 : (0:ℝ) ≤ -9.4692267608*c-3.4055087173*d+0.422625*e+2.352*Q+1.40131302049487594 := by
    linarith only [h.axial,abs_le.mp h.cap.hd,h.r5,abs_le.mp h.cap.he,abs_le.mp h.cap.hf]
  unfold curve freePart gain gauge payment payment2 ceiling excess excess2 anchor ridge
  linear_combination
    (x^0*(1-x)^6) * h0 +
    (x^1*(1-x)^5) * h1 +
    (x^2*(1-x)^4) * h2 +
    (x^3*(1-x)^3) * h3 +
    (x^4*(1-x)^2) * h4 +
    (x^5*(1-x)^1) * h5 +
    (x^6*(1-x)^0) * h6

end FrustratedXXZ.Crown
