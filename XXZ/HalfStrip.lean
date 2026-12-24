module

public import XXZ.IRLimits

/-!
# Strict order for every minimizer on a nontrivial interval of repulsive couplings
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Instrument


variable {t K : ℝ} {ω : State}

theorem unit_center (ht : 0 < t) (h : Minimizes t K (2*K) ω) :
    Minimizes 1 (K/t) (2*(K/t)) ω := by
  have he (η : State) : densityEnergy 1 (K/t) (2*(K/t)) η * t =
      densityEnergy t K (2*K) η := by
    unfold densityEnergy
    field_simp
  refine ⟨h.1,fun η hη => le_of_mul_le_mul_right ?_ ht⟩
  rw [he,he]
  exact h.2 η hη

theorem near_xy (K : ℝ) {b : ℝ} (hw : ∀ ω, Minimizes 1 K (2*K) ω → b < condensate ω) :
    ∀ᶠ r in 𝓝 K, 0 ≤ r → ∀ ω, Minimizes 1 r (2*r) ω → b < condensate ω := by
  by_contra hn
  rw [not_eventually] at hn
  obtain ⟨r,hr,hb⟩ := exists_seq_forall_of_frequently hn
  push Not at hb
  choose p v hv he using hb
  obtain ⟨ω,u,_,hu,hω⟩ := ti_subseq (m := v) (fun i => (hv i).1)
  have hr' := hr.comp hu.tendsto_atTop
  have hm : Minimizes 1 K (2*K) ω :=
    min_limit (z := fun n => (1,r (u n),2*r (u n))) (p := (1,K,2*K))
      (tendsto_const_nhds.prodMk_nhds (hr'.prodMk_nhds (hr'.const_mul 2))) hω (fun _ => hv _)
  have hc := pair_continuity (by norm_num : (0:ℝ) < 1) tendsto_const_nhds hr' hω hm
    (fun _ => by norm_num) (fun _ => p _) (fun _ => hv _)
  exact (hw _ hm).not_ge (le_of_tendsto hc (Eventually.of_forall fun _ => he _))

theorem strip :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t K, 0 < t → 0 ≤ K → K < δ*t →
      1/50 < M t K (2*K) ∧
      ∀ ω, Minimizes t K (2*K) ω → 1/10000 < condensate ω := by
  have hb : ∀ ω, Minimizes 1 0 (2*0) ω → 1/10000 < condensate ω := by
    intro ω h
    have hr := half_rho (by norm_num) le_rfl h
    have hh := (zero_condensed (by norm_num : (0:ℝ) < 1)
      (by norm_num [XY.band,Set.mem_Ioo]) h).2.2.2.1
    norm_num [minority,hr] at hh
    exact hh
  obtain ⟨δ,hd,he⟩ := Metric.mem_nhds_iff.mp (near_xy 0 hb)
  refine ⟨δ,hd,fun t K ht hk he' => ?_⟩
  have hc (ω : State) (hm : Minimizes t K (2*K) ω) : 1/10000 < condensate ω :=
    he (show K/t ∈ Metric.ball 0 δ from by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg hk ht.le)]
      exact (div_lt_iff₀ ht).mpr he') (div_nonneg hk ht.le) ω (unit_center ht hm)
  obtain ⟨ω,hw⟩ := ti_exists t K (2*K)
  exact ⟨by nlinarith [hc _ hw,hw.condensate_le,M_nonneg t K (2*K)],hc⟩

end XY.Square.Instrument
