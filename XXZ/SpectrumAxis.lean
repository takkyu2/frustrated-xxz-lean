module

public import XXZ.SpectrumPlane

/-!
# A checkerboard atom for the entire ray from 133/100
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Momentum.Spectrum

open Finset Matrix Instrument Pulse.Axis

variable {L n j : ℕ} {t K r s a b A B C D J x y z d : ℝ}
  {m : ℤ} {ψ : Wave (Site L)} {q : Bool} {p : Site L} {ω : State}

theorem axis_algebra (ha : 1.33 ≤ d) (hz : 0 ≤ z) (ho : z ≤ 0.14)
    (he : 0.111292 + 0.210692*d ≤ 2*x + d*z) (hx : 0 ≤ x) :
    1/2000 + ((0.575^2+2*x/d)*0.24614 + (2*x/d)*0.22588)/(4*0.575) <
    linear (adjust testAxisX (1.33/d)) testAxisZ d x z
      (1.33/d*1.334436) (1.33/d*(-0.052322)) 0.782507 (-0.032793) := by
  have hr := axis_range ha hz ho he
  have hp : 0 < d := by linarith
  change _ < 4*((x+d*z)*(1.33/d*1.334436)+(z+d*x)*(1.33/d*(-0.052322))+
    2*x*0.782507+2*x*(-0.032793)) - 2*d*x*((1.33/d)^2*0.451284) -
    2*z*0.305793 + x*0.913039 + z*0.678858 - (5.164549+2.87199308)/4
  rw [div_pow]
  field_simp
  linarith only [hr,hp,hx,hz,mul_nonneg hp.le hx,mul_nonneg hp.le hz]

theorem axis_net (h : Selected t K ω) (ht : 0 < t) (hk : 0 < K)
    (hd : K = 2*t*d) (ha : 1.33 ≤ d) (hz : 0 ≤ Cz ω) (ho : Cz ω ≤ 0.14) (hx : 0 ≤ Cx ω) :
    1/2000 < bz ω := by
  have hp : 0 < d := by linarith
  have hr : 0 < 1.33/d := by positivity
  have hs : 1.33/d ≤ 1 := (div_le_one hp).mpr ha
  have hu := z_bound h ht hk hd (adjust_fit fitAxisX hr) fitAxisZ (by decide)
    (by norm_num : (0:ℝ)<0.575) (by positivity) price5 price6
  have hv := remove h ht hp.le hx hz (P:=adjust testAxisX (1.33/d)) (Q:=testAxisZ)
    (by
      change 4*((1.33/d)^2*0.451284)+8*0.305793 ≤ 4.25148
      linarith only [pow_le_one₀ hr.le hs (n:=2)])
    (by
      change 4*d^2*((1.33/d)^2*0.451284) ≤ 3.19310508
      rw [div_pow]
      field_simp
      nlinarith only [sq_nonneg d])
    (mul_le_mul_of_nonneg_left momentsAxisX.1 hr.le)
    (mul_le_mul_of_nonneg_left momentsAxisX.2 hr.le) momentsAxisZ.1 momentsAxisZ.2
  have hm := axis_algebra ha hz ho (floor_axis h ht hk.le hd) hx
  exact (lt_sub_iff_add_lt.mpr (hm.trans_le hv)).trans_le hu

theorem axis_order (h : Selected t K ω) (ht : 0 < t) (hu : 133*t ≤ 50*K) :
    1/2000 < bz ω := by
  have hk : 0 < K := by linarith
  let d := K/(2*t)
  have hd : K = 2*t*d := (mul_div_cancel₀ _ (by positivity : 2*t ≠ 0)).symm
  have ha : 1.33 ≤ d := (le_div_iff₀ (by positivity : 0 < 2*t)).mpr (by linarith)
  have he := floor_axis h ht hk.le hd
  have hh : Cx ω ≤ Cz ω := by
    apply le_of_mul_le_mul_left _ (show 0 < K-2*t by linarith)
    linarith only [h.compare ht]
  by_cases H : Cz ω ≤ 0.14
  · have hx : 0 ≤ Cx ω := by
      linarith only [ha,he,mul_le_mul_of_nonneg_left H (show 0 ≤ d by linarith)]
    exact axis_net h ht hk hd ha (hx.trans hh) H hx
  have hx : Cx ω ≤ 0.109 := by linarith only [H,Cluster.upper h ht]
  have h1 : 4*t*Cx ω/K ≤ 0.164 := by
    rw [div_le_iff₀ hk]
    linarith only [mul_le_mul_of_nonneg_left hx ht.le,hu,ht]
  have hr := h.axis_test ht hk (by norm_num : (0:ℝ)<0.535) h1 (by norm_num)
  norm_num at hr
  linarith only [hr,H]

end XY.Square.Momentum.Spectrum
