module

public import XXZ.LeeSlope
public import XXZ.TopState

/-!
# Rigidity of the condensate radius by analytic continuation of the transverse support
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ray

open Metric

variable {t K μ x : ℝ} {ω η : State}

def penalized (t K μ : ℝ) := cone t K μ (fun v => -condensate v)

theorem test (h : Minimizes t K μ ω) (hx : 0 < x) :
    x * transverse ω - condensate ω ≤ penalized t K μ x := by
  apply le_csSup _ (Set.mem_image_of_mem (fun w => x * transverse w + -condensate w)
    (show ω ∈ {v | Minimizes t K μ v} from h))
  refine ⟨x*M t K μ,?_⟩
  rintro _ ⟨v,hv,rfl⟩
  have h' : Minimizes t K μ v := hv
  exact (add_le_of_nonpos_right (neg_nonpos.mpr (condensate_range h'.1).1)).trans
    (mul_le_mul_of_nonneg_left h'.le_M hx.le)

theorem large (t K μ : ℝ) :
    ∀ᶠ x in atTop, penalized t K μ x = x*M t K μ + -((M t K μ)^2/4) := by
  filter_upwards [eventually_gt_atTop (M t K μ)] with x hx
  have hx' := (M_nonneg t K μ).trans_lt hx
  obtain ⟨u,hu,he,hf⟩ := maximal_condensate t K μ
  apply le_antisymm
  · apply csSup_le
    · exact ⟨_,u,hu.1,rfl⟩
    rintro _ ⟨w,hw,rfl⟩
    have h : Minimizes t K μ w := hw
    dsimp only
    rw [transverse_eq h.1.1]
    nlinarith only [amplitude_le h.1, sq_nonneg (M t K μ - 2*‖amplitude w‖),
      mul_nonneg (sub_nonneg.mpr (by linarith : M t K μ / 2 ≤ x)) (sub_nonneg.mpr h.amplitude_le_M),
      mul_le_mul_of_nonneg_left (Complex.re_le_norm (amplitude w)) hx'.le]
  simpa only [he,hf,sub_eq_add_neg] using test hu.1 hx'

theorem radius (hp : Envelope (penalized t K μ)) (h : Minimizes t K μ ω) :
    condensate ω = (M t K μ)^2/4 := by
  apply le_antisymm h.condensate_le
  have hh : ∀ᶠ x in 𝓝[>] (0:ℝ), x*transverse ω - condensate ω ≤
      x*M t K μ + -((M t K μ)^2/4) := by
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (test h hx).trans_eq (hp.rigid (large t K μ) x hx)
  have ht : Tendsto (fun x => x) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hl := le_of_tendsto_of_tendsto
    ((ht.mul_const (transverse ω)).sub_const (condensate ω))
    ((ht.mul_const (M t K μ)).add_const (-((M t K μ)^2/4))) hh
  simpa using hl

theorem rotate_top (hp : Envelope (penalized t K μ)) (h : Extremal t K μ ω) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ phase z ω ∈ Upper.top t K μ := by
  have he := radius hp h.1
  rw [h.condensed] at he
  have ha : 2 * ‖amplitude ω‖ = M t K μ :=
    (sq_eq_sq₀ (by positivity) (M_nonneg t K μ)).mp (by nlinarith)
  by_cases hz : amplitude ω = 0
  · rw [hz,norm_zero,mul_zero] at ha
    exact ⟨1,norm_one, h.1.phase norm_one,Upper.zero_maximal ha.symm (h.1.phase norm_one)⟩
  let z : ℂ := (‖amplitude ω‖:ℂ)/amplitude ω
  have hu : ‖z‖ = 1 := by simp [z,hz]
  refine ⟨z,hu,h.1.phase hu,?_⟩
  rw [transverse_eq (h.1.phase hu).1.1,phase_amplitude,show z * amplitude ω =
    (‖amplitude ω‖:ℂ) from div_mul_cancel₀ _ hz,Complex.ofReal_re,ha]

theorem agreement (ht : 0 < t) (hk : |K| ≤ 2*t) (hp : Envelope (penalized t K μ)) :
    Agree t K μ := by
  intro ω η hw hv w hc
  apply Upper.equal_on (min_compact t K μ) hw hv w
  intro a b ha hb
  obtain ⟨z,hz,za⟩ := rotate_top hp (ω := a) ⟨ha.1,fun u v i j => ha.2 u i v j⟩
  obtain ⟨u,hu,ub⟩ := rotate_top hp (ω := b) ⟨hb.1,fun u v i j => hb.2 u i v j⟩
  have he := Upper.maximal_neutral ht hk za.1 za.2 ub.1 ub.2 w hc
  rwa [phase_neutral hz _ _ hc, phase_neutral hu _ _ hc] at he

end XY.Square.Ray
