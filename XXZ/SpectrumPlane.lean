module

public import XXZ.SpectrumIntervals
public import XXZ.RebateAxis

/-!
# A uniform transverse lower bound up to 89/200
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Momentum.Spectrum

open Finset Matrix Instrument Pulse.Axis

variable {L n j : ℕ} {t K r s a b A B C D J x y z d : ℝ}
  {m : ℤ} {ψ : Wave (Site L)} {q : Bool} {p : Site L} {ω : State}

theorem plane_net (h : Selected t K ω) (ht : 0 < t) (hk : 0 < K)
    (hd : K = 2*t*d) (ha : 0.30 ≤ d) (hb : d ≤ 0.445) (hz : 0 ≤ Cz ω) (ho : Cz ω ≤ Cx ω) :
    1/1000 < condensate ω := by
  have hx := hz.trans ho
  have hd' : 0 ≤ d := by linarith
  have hu := x_bound h ht hk hd fitPlaneX fitPlaneZ (by decide) (by norm_num : (0:ℝ)<0.555)
    (by positivity) (by positivity) price2 price3
  have hv := remove h ht hd' hx hz (P:=testPlaneX) (Q:=testPlaneZ)
    (by norm_num [testPlaneX,testPlaneZ,table]) (by
      change 4*d^2*0.057734 ≤ 0.04573111
      linarith only [pow_le_pow_left₀ hd' hb 2])
    momentsPlaneX.1 momentsPlaneX.2 momentsPlaneZ.1 momentsPlaneZ.2
  change 4*((Cx ω+d*Cz ω)*0.118911+(Cz ω+d*Cx ω)*(-0.009801)+
    2*Cx ω*0.222175+2*Cx ω*(-0.030987)) -
    2*d*Cx ω*0.057734 - 2*Cz ω*0.078617 + Cx ω*0.499775 + Cz ω*0.645487 -
      (0.360127+0.69166)/4 ≤ _ at hv
  have hr := plane_range ha hb hz ho (floor_plane h ht hk.le hd)
  norm_num at hu
  linarith only [hv,hu,hr,hx,hz,mul_nonneg hd' hx,mul_nonneg hd' hz]

theorem plane_order (h : Selected t K ω) (ht : 0 < t) (hk : 0 ≤ K) (hu : 100*K ≤ 89*t) :
    1/1000 < condensate ω := by
  by_cases H : 5*K ≤ 3*t
  · exact h.plane_order ht hk H
  have hk' : 0 < K := by linarith
  let d := K/(2*t)
  have hd : K = 2*t*d := (mul_div_cancel₀ _ (by positivity : 2*t ≠ 0)).symm
  have ha : 0.30 ≤ d := (le_div_iff₀ (by positivity : 0 < 2*t)).mpr (by linarith)
  have hb : d ≤ 0.445 := (div_le_iff₀ (by positivity : 0 < 2*t)).mpr (by linarith)
  have ho : Cz ω ≤ Cx ω :=
    sub_nonneg.mp (nonneg_of_mul_nonneg_right (h.compare ht) (by linarith))
  rcases le_total 0 (Cz ω) with hz|hz
  · exact plane_net h ht hk' hd ha hb hz ho
  have hx : 0.14 ≤ Cx ω := by
    linarith only [ha,floor_plane h ht hk hd,
      mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ d by linarith) hz]
  have hx' : 0 ≤ Cx ω := by linarith
  have h1 : (2*t*Cx ω + K*Cz ω)/(2*t) ≤ Cx ω := by
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_nonpos_of_nonneg_of_nonpos hk hz]
  have h2 : (K*Cx ω + 2*t*Cz ω)/(2*t) ≤ 0.445*Cx ω := by
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_nonpos_of_nonneg_of_nonpos ht.le hz,mul_le_mul_of_nonneg_right hu hx']
  have hh := h.plane_test ht hk (by norm_num : (0:ℝ)<0.45) h1 h2 hx' (by positivity)
  norm_num at hh
  linarith only [hx,hh]

end XY.Square.Momentum.Spectrum
