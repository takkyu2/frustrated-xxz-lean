module

public import XXZ.WindowLimit
public import XXZ.CenterProfile

/-!
# Neutral agreement, phase circle and optical lower bound at repulsive easy-plane centers
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square


variable {t K μ : ℝ} {ω : State}

theorem center_weight (ht : 0 < t) (hk : 0 ≤ K) (hu : K < 2*t) (hw : Minimizes t K (2*K) ω) :
    ∃ D, (∀ k, Optical t K (2*K) k D) ∧ t * (M t K (2*K))^2/4 ≤ D ∧ D ≤ 2*t*G ω := by
  have ha := Pulse.center_agreement ht hk hu
  obtain ⟨η,hη⟩ := exists_bulk t K (2*K)
  have hm := bulk_minimizes ht hη
  obtain ⟨f,D,_,hf,hd,hD,hb⟩ := hη.center_profile ht hk
  have he : G η = G ω := congrArg Complex.re (ha η ω hm hw [(0,true),(step false,false)] rfl)
  rw [he] at hb
  rw [ha.M_sq hm,← mul_div_assoc] at hD
  refine ⟨D,fun k => ⟨f,?_,hd⟩,hD,hb⟩
  intro ν hν ε heps
  by_contra hh
  rw [not_eventually] at hh
  obtain ⟨N,hN,hn⟩ := exists_seq_forall_of_frequently hh
  push Not at hn
  choose φ hg hl using hn
  have hc := ((pure_exhausts ht hN hg).matches ha hm).neutral
  have htend := (hf ν hν).2.2 N φ hN hg hc k
  obtain ⟨i,hi⟩ := (Metric.tendsto_nhds.mp htend ε heps).exists
  rw [Real.dist_eq] at hi
  exact (not_lt.mpr (hl i)) hi


theorem center_M_limit (ht : 0 < t) (hk : 0 ≤ K) (hu : K < 2*t)
    {u r : ℕ → ℝ} (hp : ∀ i, 0 < u i) (hq : ∀ i, 0 ≤ r i)
    (hv : Tendsto u atTop (𝓝 t)) (hw : Tendsto r atTop (𝓝 K)) :
    Tendsto (fun i => M (u i) (r i) (2*r i)) atTop (𝓝 (M t K (2*K))) := by
  choose v he _ hc using fun i => maximal_condensate (u i) (r i) (2*r i)
  have hh := Pulse.center_agreement ht hk hu
  apply tendsto_of_subseq_tendsto
  intro f hf
  obtain ⟨w,g,_,hg,hg'⟩ := ti_subseq (m := v ∘ f) (fun i => (he _).1.1)
  have ha := (hv.comp hf).comp hg.tendsto_atTop
  have hb := (hw.comp hf).comp hg.tendsto_atTop
  have hm : Minimizes t K (2*K) w :=
    min_limit (ha.prodMk_nhds (hb.prodMk_nhds (hb.const_mul 2))) hg' (fun i => (he _).1)
  have hl := Instrument.pair_continuity ht ha hb hg' hm (fun _ => hp _) (fun _ => hq _)
    (fun _ => (he _).1)
  rw [hh.M_sq hm] at hl
  refine ⟨g,?_⟩
  simpa only [Function.comp_def,hc,mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0),
    Real.sqrt_sq (M_nonneg _ _ _)] using (hl.const_mul 4).sqrt

theorem center_continuous :
    ContinuousOn (fun p : ℝ × ℝ => M p.1 p.2 (2*p.2))
      {p | 0 < p.1 ∧ 0 ≤ p.2 ∧ p.2 < 2*p.1} := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_iff_continuousAt.mpr
  intro p
  apply tendsto_of_subseq_tendsto
  intro f hf
  have hl := continuous_subtype_val.continuousAt.tendsto.comp hf
  exact ⟨id,center_M_limit p.2.1 p.2.2.1 p.2.2.2 (fun i => (f i).2.1)
    (fun i => (f i).2.2.1) (continuous_fst.continuousAt.tendsto.comp hl)
    (continuous_snd.continuousAt.tendsto.comp hl)⟩

end XY.Square
