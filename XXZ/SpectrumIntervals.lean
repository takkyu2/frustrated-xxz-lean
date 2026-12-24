module

public import XXZ.SpectrumMerge
public import XXZ.BathFormula

/-!
# Rational endpoint inequalities for the center and the ordered axis
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Momentum.Spectrum

open Finset Matrix Instrument Pulse.Axis

variable {L n j : ℕ} {t K r s a b A B C D J x y z d : ℝ}
  {m : ℤ} {ψ : Wave (Site L)} {q : Bool} {p : Site L} {ω : State}

theorem floor_plane (h : Selected t K ω) (ht : 0 < t) (hk : 0 ≤ K) (hd : K = 2*t*d) :
    0.26715 + 0.053935*d ≤ 2*Cx ω + d*Cz ω := by
  have he := Bath.plane ht.le hk (by norm_num : (0:ℝ) < 0.11367) (by norm_num)
  rw [h.energy ht,Bath.formula,hd] at he
  rw [hd] at hk
  norm_num at he
  apply le_of_mul_le_mul_left _ ht
  linarith only [he,hk,ht]

theorem floor_axis (h : Selected t K ω) (ht : 0 < t) (hk : 0 ≤ K) (hd : K = 2*t*d) :
    0.111292 + 0.210692*d ≤ 2*Cx ω + d*Cz ω := by
  have he := Bath.axis ht.le hk (by norm_num : (0:ℝ) < 0.11773) (by norm_num)
  rw [h.energy ht,Bath.formula,hd] at he
  rw [hd] at hk
  norm_num at he
  apply le_of_mul_le_mul_left _ ht
  linarith only [he,hk,ht]

theorem plane_range (ha : 0.30 ≤ d) (hb : d ≤ 0.445) (hz : 0 ≤ z) (ho : z ≤ x)
    (he : 0.26715 + 0.053935*d ≤ 2*x + d*z) :
    0.3151 < (2.33733 - 0.29497*d)*x + (0.30875 + 0.30805*d)*z := by
  let a := 2.33733 - 0.29497*d
  let b := 0.30875 + 0.30805*d
  let e := 0.26715 + 0.053935*d
  have hp := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
  have hu : 0.3151*2 < a*e := by unfold a e; linarith only [ha,hb,hp]
  have hv : 0.3151*(2+d) < (a+b)*e := by
    unfold a b e
    linarith only [ha,hb,sq_nonneg d]
  change 0.3151 < a*x + b*z
  rcases le_total (a*d) (2*b) with h|h
  · have hn : 0 ≤ a := by unfold a; linarith
    change e ≤ _ at he
    linarith only [mul_le_mul_of_nonneg_left he hn,mul_le_mul_of_nonneg_right h hz,hu]
  have hn : 0 ≤ a+b := by unfold a b; linarith
  apply lt_of_mul_lt_mul_right _ (by linarith : 0 ≤ 2+d)
  change e ≤ _ at he
  linarith only [mul_le_mul_of_nonneg_left he hn,
    mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ho),hv]

theorem axis_range (ha : 1.33 ≤ d) (hz : 0 ≤ z) (ho : z ≤ 0.14)
    (he : 0.111292 + 0.210692*d ≤ 2*x + d*z) :
    2.0451*d < (6.63239*d+5.09219)*x + (7.16647*d - 0.27836)*z := by
  let a := 6.63239*d + 5.09219
  let b := 7.16647*d - 0.27836
  let e := 0.111292 + 0.210692*d
  have hu : 2*2.0451*d < a*e := by
    unfold a e
    linarith only [ha,sq_nonneg (d-1.33)]
  have hv : 2*2.0451*d < a*e + (2*b-a*d)*0.14 := by
    unfold a b e
    linarith only [ha,sq_nonneg (d-1.33)]
  have hn : 0 ≤ a := by unfold a; linarith
  change 2.0451*d < a*x + b*z
  change e ≤ _ at he
  rcases le_total (a*d) (2*b) with h|h
  · linarith only [mul_le_mul_of_nonneg_left he hn,mul_le_mul_of_nonneg_right h hz,hu]
  linarith only [mul_le_mul_of_nonneg_left he hn,
    mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr ho),hv]

end XY.Square.Momentum.Spectrum
