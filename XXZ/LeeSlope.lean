module

public import XXZ.Tangent

/-!
# Differentiable auxiliary pressure and one-sided magnetic slope at zero
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ray

open Metric

variable {t K μ x a b : ℝ} {f : ℝ → ℝ}

theorem Envelope.contact (hf : Envelope f) (hx : 0 < x) (he : f x = x*a+b)
    (hle : ∀ y, y*a+b ≤ f y) : HasDerivAt f a x := by
  have hd := (hf.analytic x hx).differentiableAt.hasDerivAt
  have hh : IsLocalMin (f - fun y : ℝ => y*a+b) x := by
    filter_upwards with y
    simp only [Pi.sub_apply,he,sub_self]
    exact sub_nonneg.mpr (hle y)
  have hc := hh.hasDerivAt_eq_zero (hd.sub (((hasDerivAt_id' x).mul_const a).add_const b))
  rw [one_mul,sub_eq_zero] at hc
  exact hc ▸ hd

theorem tangent_contact (ht : 0 < t) (hk : |K| < 2*t) (μ a b c : ℝ)
    (hx : 0 < x) {ω : State} (hw : Minimizes t K μ ω)
    (he : cone t K μ (fun η => -densityEnergy a b c η) x =
      x*transverse ω + -densityEnergy a b c ω) :
    HasDerivAt (cone t K μ (fun η => -densityEnergy a b c η)) (transverse ω) x :=
  (tangent ht hk μ a b c).contact hx he (cone_le (continuous_densityEnergy a b c).neg hw)

theorem tilt_contact (ht : 0 < t) (hk : |K| ≤ 2*t) (μ : ℝ)
    (hx : 0 < x) {ω : State} (hw : TI ω)
    (he : tilt t K μ x = x*transverse ω + -densityEnergy t K μ ω) :
    HasDerivAt (tilt t K μ) (transverse ω) x := by
  have hh : Envelope (tilt t K μ) := by simpa using tilted_envelope ht hk μ 0
  exact hh.contact hx he (fun y => (tilt_max t K μ y).choose_spec.2.2 _ hw)

theorem zero_slope (t K μ : ℝ) :
    Tendsto (fun x => (tilt t K μ x - pressure t K μ)/x) (𝓝[>] 0) (𝓝 (M t K μ)) := by
  let g := fun r => value {ω | TI ω} (fun w => -r * (densityEnergy t K μ w + pressure t K μ)) 1
  have hg (r : ℝ) : ∃ ω, TI ω ∧ g r = transverse ω - r*(densityEnergy t K μ ω + pressure t K μ) ∧
      ∀ v, TI v → transverse v - r*(densityEnergy t K μ v + pressure t K μ) ≤ g r := by
    have hc : Continuous (fun w => -r * (densityEnergy t K μ w + pressure t K μ)) :=
      continuous_const.mul ((continuous_densityEnergy _ _ _).add continuous_const)
    obtain ⟨ω,hw⟩ := ti_exists t K μ
    simpa only [g,Set.mem_ofPred_eq,one_mul,neg_mul,sub_eq_add_neg] using
      value_attain ti_compact ⟨ω,hw.1⟩ hc 1
  have hlim : Tendsto g atTop (𝓝 (M t K μ)) := by
    apply penalty_limit continuous_transverse
      ((continuous_densityEnergy t K μ).add (continuous_const (y := pressure t K μ)))
    · intro w hw
      change 0 ≤ densityEnergy t K μ w + pressure t K μ
      linarith only [variational_bound t K μ hw]
    · intro r
      obtain ⟨w,hw,he,_⟩ := hg r
      exact ⟨w,hw,he⟩
    · intro r
      obtain ⟨w,hw,he,_⟩ := M_attained t K μ
      simpa only [he,hw.1.pressure,neg_add_cancel,mul_zero,sub_zero]
        using (hg r).choose_spec.2.2 w hw.1.1
    intro w hw he
    exact (min_iff.mpr ⟨hw,eq_neg_of_add_eq_zero_left he⟩).le_M
  apply (hlim.comp tendsto_inv_nhdsGT_zero).congr'
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hp : 0 < x := hx
  obtain ⟨w,hw,he,hu⟩ := hg x⁻¹
  obtain ⟨v,hv,hl,hb⟩ := tilt_max t K μ x
  rw [Function.comp_apply,eq_div_iff hp.ne']
  apply le_antisymm
  · rw [he]
    field_simp
    linarith only [hb w hw]
  rw [hl]
  have hf := hu v hv
  field_simp at hf
  rw [one_div] at hf
  linarith only [hf]

end XY.Square.Ray
