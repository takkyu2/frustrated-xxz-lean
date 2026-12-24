module

public import XXZ.Tilted

/-!
# Full tangential support in the three physical couplings inside the open easy plane
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ray

open Metric

variable {t K μ x : ℝ} {ω : State}

def drift (t K μ a b c r x : ℝ) :=
  tilt (r*t+a) (r*K+b) (r*μ+c) x + -(r * pressure t K μ)

theorem tilt_comp (t K μ a b c r x : ℝ) (ω : State) :
    x*transverse ω - densityEnergy (r*t+a) (r*K+b) (r*μ+c) ω + -(r * pressure t K μ) =
    x*transverse ω + -densityEnergy a b c ω -
      r * (densityEnergy t K μ ω + pressure t K μ) := by
  unfold densityEnergy
  ring

theorem drift_limit (t K μ a b c x : ℝ) :
    Tendsto (fun r => drift t K μ a b c r x) atTop
      (𝓝 (cone t K μ (fun ω => -densityEnergy a b c ω) x)) := by
  have hv := (continuous_densityEnergy a b c).neg
  obtain ⟨v,hv',he,hu⟩ := cone_max t K μ hv x
  apply penalty_limit (f := fun ω => x*transverse ω + -densityEnergy a b c ω)
    (c := fun ω => densityEnergy t K μ ω + pressure t K μ)
  · exact (continuous_const.mul continuous_transverse).add hv
  · exact (continuous_densityEnergy _ _ _).add continuous_const
  · intro w hw
    linarith only [variational_bound t K μ hw]
  · intro r
    obtain ⟨w,hw,hw',_⟩ := tilt_max (r*t+a) (r*K+b) (r*μ+c) x
    exact ⟨w,hw,by rw [drift,hw',tilt_comp]⟩
  · intro r
    obtain ⟨_,_,_,hmax⟩ := tilt_max (r*t+a) (r*K+b) (r*μ+c) x
    have hl := add_le_add_left (hmax v hv'.1) (-(r * pressure t K μ))
    rw [tilt_comp,hv'.pressure,neg_add_cancel,mul_zero,sub_zero] at hl
    exact he.le.trans hl
  intro w hw hw'
  exact hu w (min_iff.mpr ⟨hw,eq_neg_of_add_eq_zero_left hw'⟩)

theorem open_ray (ht : 0 < t) (hk : |K| < 2*t) (a b : ℝ) :
    ∀ᶠ r : ℝ in atTop, 0 < r*t+a ∧ |r*K+b| ≤ 2*(r*t+a) := by
  have h₁ := tendsto_id.atTop_mul_const ht
  have h₂ := tendsto_id.atTop_mul_const (sub_pos.mpr hk)
  filter_upwards [eventually_ge_atTop 0,h₁.eventually (eventually_gt_atTop (-a)),
    h₂.eventually (eventually_gt_atTop (|b|-2*a))] with r hr h h'
  simp only [id_eq] at h h'
  refine ⟨by linarith,(abs_add_le _ _).trans ?_⟩
  rw [abs_mul,abs_of_nonneg hr]
  linarith only [h']

theorem tangent (ht : 0 < t) (hk : |K| < 2*t) (μ a b c : ℝ) :
    Envelope (cone t K μ (fun ω => -densityEnergy a b c ω)) := by
  let F := drift t K μ a b c
  let S := fun r => 0 < r*t+a ∧ |r*K+b| ≤ 2*(r*t+a)
  have he : ∀ᶠ r in atTop, S r := open_ray ht hk a b
  let G := fun r => if S r then F r else (fun x : ℝ => x*0+0)
  have hg (r) : Envelope (G r) := by
    unfold G
    split
    · rename_i hs
      exact tilted_envelope hs.1 hs.2 _ _
    exact affine _ _
  have hsame : G =ᶠ[atTop] F := he.mono fun r hr => ite_eq_left hr
  apply Envelope.limit hg (l := atTop)
  · intro x _
    exact (drift_limit t K μ a b c x).congr' (hsame.mono fun _ hr => congrFun hr.symm _)
  intro R hR
  let C := cone t K μ (fun ω => -densityEnergy a b c ω)
  refine ⟨max (C R + 1) (C 0 + 1),?_⟩
  filter_upwards [hsame,(drift_limit t K μ a b c R).eventually
    (gt_mem_nhds (show C R < C R + 1 by linarith)),
    (drift_limit t K μ a b c 0).eventually
    (gt_mem_nhds (show C 0 < C 0 + 1 by linarith))]
      with r hr hr' hr₀ x hx hx'
  rw [hr]
  obtain ⟨w,hw,hw',_⟩ := tilt_max (r*t+a) (r*K+b) (r*μ+c) x
  change F r R < C R + 1 at hr'
  change F r 0 < C 0 + 1 at hr₀
  unfold F drift at *
  rw [hw']
  rcases le_total 0 (transverse w) with hn|hn
  · apply le_max_of_le_left
    obtain ⟨_,_,_,hl⟩ := tilt_max (r*t+a) (r*K+b) (r*μ+c) R
    linarith only [mul_le_mul_of_nonneg_right hx' hn,hl w hw,hr']
  apply le_max_of_le_right
  obtain ⟨_,_,_,hl⟩ := tilt_max (r*t+a) (r*K+b) (r*μ+c) 0
  linarith only [mul_nonpos_of_nonneg_of_nonpos hx.le hn,hl w hw,hr₀]

end XY.Square.Ray
