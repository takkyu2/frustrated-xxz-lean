module

public import Mathlib

/-!
# Schwarz–Pick contraction in the open upper half-plane
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Upper

open Complex

def H := {z : ℂ | 0 < z.im}

def cayley (w z : ℂ) := (z-w) / (z-conj w)
def restore (w v : ℂ) := (w-v*conj w) / (1-v)

theorem dist_id (z w : ℂ) :
    ‖z - conj w‖^2 = ‖z - w‖^2 + 4 * z.im * w.im := by
  simp only [Complex.sq_norm,normSq_apply,sub_re,sub_im,conj_re,conj_im]
  ring

theorem ne_conj {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) : z - conj w ≠ 0 := by
  intro e
  rw [sub_eq_zero.mp e,conj_im] at hz
  linarith

theorem cayley_in {z w : ℂ} (hw : 0 < w.im) (hz : 0 < z.im) :
    ‖cayley w z‖ < 1 := by
  rw [cayley,norm_div,div_lt_one (norm_pos_iff.mpr (ne_conj hz hw))]
  have he := dist_id z w
  nlinarith [mul_pos hz hw,norm_nonneg (z - conj w)]

theorem restore_right {z w : ℂ} (hw : 0 < w.im) (hz : 0 < z.im) :
    restore w (cayley w z) = z := by
  have he := ne_conj hz hw
  have ht : 1 - cayley w z ≠ 0 := by
    intro e
    have hl := cayley_in hw hz
    rw [← sub_eq_zero.mp e,norm_one] at hl
    exact (lt_irrefl _ hl)
  rw [restore,div_eq_iff ht]
  unfold cayley
  field_simp
  ring

theorem unit_ne {v : ℂ} (hv : ‖v‖ < 1) : 1-v ≠ 0 :=
  sub_ne_zero.mpr fun e => by rw [← e,norm_one] at hv; exact (lt_irrefl _ hv)

theorem restore_im (w v : ℂ) :
    (restore w v).im = w.im * (1-‖v‖^2)/‖1-v‖^2 := by
  simp only [restore,div_im,Complex.sq_norm,normSq_apply,sub_re,sub_im,one_im,one_re,
    mul_re,mul_im,conj_re,conj_im]
  ring

theorem restore_in {w v : ℂ} (hw : 0 < w.im) (hv : ‖v‖ < 1) : 0 < (restore w v).im := by
  rw [restore_im]
  exact div_pos (mul_pos hw (by nlinarith [norm_nonneg v])) (pow_pos (norm_pos_iff.mpr (unit_ne hv)) _)

theorem contraction {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g H)
    (hi : ∀ z, 0 < z.im → 0 < (g z).im)
    {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    ‖cayley (g w) (g z)‖ ≤ ‖cayley w z‖ := by
  let u := restore w
  have hr : DifferentiableOn ℂ u (Metric.ball 0 1) := by
    unfold u restore
    exact ((differentiableOn_const w).sub (differentiableOn_id.mul_const (conj w))).div
      ((differentiableOn_const (1:ℂ)).sub differentiableOn_id) (fun v hv => unit_ne (by simpa using hv))
  have ht : Set.MapsTo u (Metric.ball 0 1) H :=
    fun v hv => restore_in hw (by simpa using hv)
  have ha : DifferentiableOn ℂ (g ∘ u) (Metric.ball 0 1) := hg.comp hr ht
  let f := fun v => cayley (g w) (g (u v))
  have hf : DifferentiableOn ℂ f (Metric.ball 0 1) :=
    (ha.sub_const _).div (ha.sub_const _) (fun v hv => ne_conj (hi _ (ht hv)) (hi _ hw))
  have hp : Set.MapsTo f (Metric.ball 0 1) (Metric.closedBall 0 1) := by
    intro v hv
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (cayley_in (hi _ hw) (hi _ (ht hv))).le
  have h0 : f 0 = 0 := by simp [f,u,cayley,restore]
  have he := Complex.norm_le_norm_of_mapsTo_ball hf hp h0 (cayley_in hw hz)
  simpa only [f,u,restore_right hw hz] using he

theorem schwarz {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g H)
    (hi : ∀ z, 0 < z.im → 0 < (g z).im)
    {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    ‖g z-g w‖^2 * (z.im*w.im) ≤ ‖z-w‖^2 * ((g z).im*(g w).im) := by
  have he := contraction hg hi hz hw
  rw [cayley,cayley,norm_div,norm_div,div_le_div_iff₀
    (norm_pos_iff.mpr (ne_conj (hi _ hz) (hi _ hw))) (norm_pos_iff.mpr (ne_conj hz hw))] at he
  have hs := pow_le_pow_left₀ (by positivity) he 2
  rw [mul_pow,mul_pow,dist_id,dist_id] at hs
  linarith only [hs]

theorem schwarz_anti {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g H)
    (hi : ∀ z, 0 < z.im → (g z).im ≤ 0)
    {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im) :
    ‖g z-g w‖^2 * (z.im*w.im) ≤ ‖z-w‖^2 * ((g z).im*(g w).im) := by
  have he (s : ℝ) (hs : 0 < s) :
      ‖g z-g w‖^2 * (z.im*w.im) ≤ ‖z-w‖^2 * ((s-(g z).im)*(s-(g w).im)) := by
    have hu : ∀ a : ℂ, 0 < a.im → 0 < ((s:ℂ)*I - g a).im := by
      intro a ha
      simp only [sub_im,mul_I_im,ofReal_re]
      exact sub_pos.mpr (lt_of_le_of_lt (hi _ ha) hs)
    have hh := schwarz ((differentiableOn_const _).sub hg) hu hz hw
    simpa only [Pi.sub_apply,sub_sub_sub_cancel_left, norm_sub_rev (g w), sub_im,mul_I_im,ofReal_re] using hh
  have ht : Tendsto (fun s : ℝ => ‖z-w‖^2 * ((s-(g z).im)*(s-(g w).im)))
      (𝓝[>] 0) (𝓝 (‖z-w‖^2 * ((0-(g z).im)*(0-(g w).im)))) :=
    (show Continuous (fun s : ℝ => ‖z-w‖^2 * ((s-(g z).im)*(s-(g w).im))) by
      fun_prop).continuousWithinAt
  simpa only [zero_sub,neg_mul_neg] using
    ge_of_tendsto ht (eventually_mem_nhdsWithin.mono he)

theorem vertical_deriv {g : ℂ → ℂ} {a : ℂ} (ha : HasDerivAt g a (0:ℂ)) :
    HasDerivAt (fun s : ℝ => (g ((s:ℂ)*I)).im) a.re 0 := by
  have hh : HasDerivAt (fun z : ℂ => z*I) I ((0:ℝ):ℂ) := by
    simpa using (hasDerivAt_id ((0:ℝ):ℂ)).mul_const I
  have hu : HasDerivAt g a (((0:ℝ):ℂ)*I) := by simpa using ha
  have he := ((hu.comp (h := fun z : ℂ => z*I) ((0:ℝ):ℂ) hh).mul_const (-I)).real_of_complex
  simpa [Function.comp_def,mul_neg,Complex.mul_I_re] using he

theorem vertical {g : ℂ → ℂ} {a : ℂ} (ha : HasDerivAt g a (0:ℂ)) (h0 : (g 0).im = 0) :
    Tendsto (fun s : ℝ => (g ((s:ℂ)*I)).im / s) (𝓝[>] 0) (𝓝 a.re) := by
  have he := (vertical_deriv ha).tendsto_slope_zero
  simp only [zero_add,ofReal_zero,zero_mul,h0,sub_zero,smul_eq_mul,← div_eq_inv_mul] at he
  exact he.mono_left (nhdsGT_le_nhdsNE _)

theorem slope_nonpos {g : ℂ → ℂ} {a : ℂ} (ha : HasDerivAt g a (0:ℂ)) (h0 : (g 0).im = 0)
    (hi : ∀ z, 0 < z.im → (g z).im ≤ 0) : a.re ≤ 0 := by
  refine le_of_tendsto (vertical ha h0) ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact div_nonpos_of_nonpos_of_nonneg (hi _ (by simpa using (show 0 < s from hs)))
    (le_of_lt hs)

theorem julia {g : ℂ → ℂ} {a z : ℂ} (hg : DifferentiableOn ℂ g H)
    (hi : ∀ z, 0 < z.im → (g z).im ≤ 0) (ha : HasDerivAt g a (0:ℂ))
    (h0 : (g 0).im = 0) (hz : 0 < z.im) :
    ‖g z - g 0‖ ≤ (‖z‖^2 / z.im) * ‖a‖ := by
  have ht : Tendsto (fun s : ℝ => (s:ℂ)*I) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.continuousAt.tendsto
      (x := (0:ℝ))).mul_const I |>.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  have he : ‖g z-g 0‖^2 * z.im ≤ ‖z-0‖^2 * ((g z).im*a.re) := by
    refine le_of_tendsto_of_tendsto
      (((tendsto_const_nhds.sub (ha.continuousAt.tendsto.comp ht)).norm.pow 2).mul_const _)
      (((tendsto_const_nhds.sub ht).norm.pow 2).mul ((vertical ha h0).const_mul _)) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 0 < s := hs
    have hh := schwarz_anti hg hi hz (show 0 < ((s:ℂ)*I).im by simpa)
    rw [mul_I_im,ofReal_re] at hh
    simp only [Function.comp_apply,← mul_div_assoc]
    rw [le_div_iff₀ hs',mul_assoc]
    exact hh
  rw [sub_zero] at he
  have hb : (g z).im * a.re ≤ ‖g z-g 0‖ * ‖a‖ := by
    rw [← neg_mul_neg]
    have hk : -(g z).im ≤ ‖g z-g 0‖ := by
      have hh := Complex.abs_im_le_norm (g z-g 0)
      rw [sub_im,h0,sub_zero] at hh
      exact (neg_le_abs _).trans hh
    exact mul_le_mul hk ((neg_le_abs _).trans (Complex.abs_re_le_norm _))
      (neg_nonneg.mpr (slope_nonpos ha h0 hi)) (norm_nonneg _)
  rcases (norm_nonneg (g z-g 0)).eq_or_lt with hx|hx
  · rw [← hx]
    positivity
  rw [div_mul_eq_mul_div,le_div_iff₀ hz]
  apply le_of_mul_le_mul_left _ hx
  linarith only [he,mul_le_mul_of_nonneg_left hb (sq_nonneg ‖z‖)]

end XY.Square.Upper
