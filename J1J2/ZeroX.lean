module

public import J1J2.Slopes

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix

variable {ω ξ : State} {t K g : ℝ}

/-- Extremality is only needed for one minimizing state. In the hopping gauge
the transverse order parameter has zero momentum, so ordinary translations suffice. -/
theorem ergodic_min (t K g : ℝ) : ∃ ω, Minimizer t K g ω ∧ ErgodicTable plane ω := by
  obtain ⟨ω,hw⟩ := minimizer_exists t K g
  let s := {v | TI v ∧ density t K g v = density t K g ω}
  have hs : IsCompact s := Square.ti_compact.inter_right
    (isClosed_eq (density_continuous t K g) continuous_const)
  obtain ⟨v,hv,_,he⟩ := peak hs (show ω ∈ s from ⟨hw.1,rfl⟩)
    (f := fun _ => 0) continuous_const (fun _ _ _ _ => by norm_num)
  refine ⟨v,⟨hv.1,fun u hu => hv.2.le.trans (hw.2 _ hu)⟩,hv.1,?_⟩
  intro u w hu hw' hm
  change Mid v u w at hm
  have hm' : density t K g v = (density t K g u + density t K g w)/2 := by
    rw [← hm.eq]
    simp only [density,bondMean,pair,joint,Pi.add_apply,Pi.smul_apply,Complex.add_re,
      Complex.smul_re,smul_eq_mul,Fintype.sum_bool]
    ring
  have ha := hw.2 u hu
  have hb := hw.2 w hw'
  exact he _ ⟨hu,by linarith only [ha,hb,hm',hv.2]⟩
    _ ⟨hw',by linarith only [ha,hb,hm',hv.2]⟩ hm

theorem bx_ergodic (h : ErgodicTable plane ω) : bx ω = (amplitude ω).re^2 := by
  have he (a b : Bool) :
      Tendsto (fun L => sample L (fun x => ω [(0,a),(x,b)])) atTop
        (𝓝 (ω [(0,a)] * ω [(0,b)])) := by
    simpa [plane,Shifts.word] using h.cluster [(0,a)] [(0,b)]
  have hl := (((he true true).add (he true false)).add
    ((he false true).add (he false false))).div_const (4:ℂ)
  have hr := Complex.continuous_re.continuousAt.tendsto.comp hl
  have hw : TI ω := h.1
  have hh : (((ω [(0,true)] * ω [(0,true)] + ω [(0,true)] * ω [(0,false)]) +
      (ω [(0,false)] * ω [(0,true)] + ω [(0,false)] * ω [(0,false)])) / 4).re =
      (amplitude ω).re^2 := by
    rw [creation_amplitude hw.1,← show amplitude ω = ω [(0,false)] from rfl]
    norm_num [Complex.div_ofReal_re,Complex.mul_re]
    ring
  have hy (v : ℂ) : (v/4).re = v.re/4 := by norm_num
  rw [hh] at hr
  refine tendsto_nhds_unique ((kernel_pos false hw).limit (kernel_le false hw)) ?_
  simp only [Function.comp_def,← sample_add,← sample_div,sample_re,hy] at hr
  exact hr

theorem phase_orthogonal (w : ℂ) : ∃ z : ℂ, ‖z‖ = 1 ∧ (z*w).re = 0 := by
  by_cases h : w = 0
  · exact ⟨1,norm_one,by simp [h]⟩
  refine ⟨Complex.I * ‖w‖ / w,?_,?_⟩
  · rw [norm_div,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_norm,div_self (norm_ne_zero_iff.mpr h)]
  · rw [div_mul_cancel₀ _ h]
    simp

theorem blind_x (t K g : ℝ) : ∃ ω, Minimizer t K g ω ∧ bx ω = 0 := by
  obtain ⟨ω,hw,he⟩ := ergodic_min t K g
  obtain ⟨z,hz,hr⟩ := phase_orthogonal (amplitude ω)
  have hh : ErgodicTable plane (XY.phase z ω) :=
    he.rotate (q := fun _ => z) (fun _ => hz) (by intros; rfl)
  exact ⟨_,hw.phase hz,by rw [bx_ergodic hh,phase_amplitude,hr]; norm_num⟩

theorem ground_zero_x (t K g : ℝ) : ∃ ω, Ground t K g ω ∧ bX ω = 0 := by
  obtain ⟨ω,hw,he⟩ := blind_x t K g
  have hs : xcorr (twist ω) = kernel false ω := by
    funext x
    simp only [kernel,Bool.false_eq_true,ite_false,xcorr,transverseKernel,twist_pair,
      stagger_zero,Complex.ofReal_one,one_mul,Complex.add_re,Complex.re_ofReal_mul]
    rcases mul_self_eq_one_iff.mp (stagger_unit x) with hx|hx <;> rw [hx] <;> ring
  refine ⟨_,hw.ground,?_⟩
  rw [bX,hs]
  exact he

end FrustratedXXZ
