module

public import XXZ.Equation
public import XY.Symmetry

/-!
# Extreme states, cluster averages and the transverse order parameter
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

section Extreme

variable {t K μ : ℝ} {ω η ξ : State}

theorem min_iff : Minimizes t K μ ω ↔ TI ω ∧ densityEnergy t K μ ω = -pressure t K μ := by
  constructor
  · exact fun h => ⟨h.1,h.pressure⟩
  · rintro ⟨h,he⟩
    obtain ⟨η,hη⟩ := ti_exists t K μ
    exact ⟨h,fun ξ hx => he.le.trans (hη.pressure.symm.le.trans (hη.2 ξ hx))⟩

theorem min_compact (t K μ : ℝ) : IsCompact {ω | Minimizes t K μ ω} := by
  simp only [min_iff,Set.ofPred_and]
  exact (stationary_compact plane).inter_right (isClosed_eq (continuous_densityEnergy _ _ _) continuous_const)

theorem mid_energy (h : Mid ω η ξ) (t K μ : ℝ) :
    densityEnergy t K μ ω = (densityEnergy t K μ η + densityEnergy t K μ ξ)/2 := by
  rw [← h.eq]
  simp only [densityEnergy,rho,corr,pairs,joint,Pi.add_apply, Pi.smul_apply,Complex.add_re,Complex.smul_re,
    smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem Minimizes.split (h : Minimizes t K μ ω) (hη : TI η) (hξ : TI ξ)
    (hm : Mid ω η ξ) : Minimizes t K μ η ∧ Minimizes t K μ ξ := by
  have he := mid_energy hm t K μ
  have h₁ := h.2 η hη
  have h₂ := h.2 ξ hξ
  exact ⟨⟨hη,fun z hz => (show densityEnergy t K μ η ≤ densityEnergy t K μ ω by
    linarith).trans (h.2 z hz)⟩,⟨hξ,fun z hz => (show densityEnergy t K μ ξ ≤
      densityEnergy t K μ ω by linarith).trans (h.2 z hz)⟩⟩

theorem extreme_exists (t K μ : ℝ) : ∃ ω, Extremal t K μ ω := by
  obtain ⟨ω,h⟩ := ti_exists t K μ
  obtain ⟨η,hη,_,he⟩ := peak (min_compact t K μ) h (f := fun _ => 0) continuous_const
    (fun _ _ _ _ => by norm_num)
  exact ⟨η,hη,fun _ _ hu hv hm => he _ hu _ hv hm⟩

theorem Extremal.ergodic (h : Extremal t K μ ω) : ErgodicTable plane ω := by
  refine ⟨h.1.1,?_⟩
  intro u v hu hv hm
  obtain ⟨hu',hv'⟩ := h.1.split hu hv hm
  exact h.2 u v hu' hv' hm

end Extreme

section Symmetry

variable {t K μ : ℝ} {ω η : State} {z : ℂ}

theorem Extremal.window_limit (h : Extremal t K μ ω) :
    Tendsto (fun L => window ω (Finset.univ.map (liftSite L))) atTop (𝓝 (‖amplitude ω‖^2)) := by
  have he := h.ergodic.cluster [(0,true)] [(0,false)]
  have hs (x : Cell) : ω ([(0,true)] ++ plane.word x [(0,false)]) = corr ω 0 x := by
    simp [plane,Shifts.word,corr]
  have ha : ω [(0,true)] * ω [(0,false)] = (‖amplitude ω‖^2 : ℝ) := by
    rw [creation_amplitude h.1.1.1,← show amplitude ω = ω [(0,false)] from rfl,
      Complex.conj_mul',Complex.ofReal_pow]
  simp only [hs,ha] at he
  simp only [step_window h.1.1,← sample_re]
  simpa only [Function.comp_def,Complex.ofReal_re] using
    Complex.continuous_re.continuousAt.tendsto.comp he

theorem Extremal.condensed (h : Extremal t K μ ω) :
    condensate ω = ‖amplitude ω‖^2 := by
  refine le_antisymm (ge_of_tendsto h.window_limit ?_) (amplitude_le h.1.1)
  exact Eventually.of_forall fun L =>
    condensate_le h.1.1 (F := Finset.univ.map (liftSite L)) Finset.univ_nonempty.map

theorem phase_energy (hz : ‖z‖ = 1) (t K μ : ℝ) (ω : State) :
    densityEnergy t K μ (phase z ω) = densityEnergy t K μ ω := by
  have he (x y) : phase z ω [(x,true),(y,false)] = ω [(x,true),(y,false)] :=
    phase_neutral hz _ _ (by simp [charge])
  have hi (x y) : phase z ω [(x,true),(x,false),(y,true),(y,false)] =
      ω [(x,true),(x,false),(y,true),(y,false)] := phase_neutral hz _ _ (by simp [charge])
  simp only [densityEnergy,rho,corr,pairs,joint,he,hi]

theorem Minimizes.phase (h : Minimizes t K μ ω) (hz : ‖z‖ = 1) :
    Minimizes t K μ (XY.phase z ω) := by
  refine ⟨h.1.stationary.rotate (q := fun _ => z) (fun _ => hz) (by intros; rfl),?_⟩
  intro η he
  rw [phase_energy hz]
  exact h.2 _ he

theorem Extremal.phase (h : Extremal t K μ ω) (hz : ‖z‖ = 1) :
    Extremal t K μ (XY.phase z ω) := by
  have he := h.ergodic.rotate (q := fun _ => z) (fun _ => hz) (by intros; rfl)
  exact ⟨h.1.phase hz,fun u v hu hv => he.2 u v hu.1 hv.1⟩

end Symmetry

section PhaseCircle

variable {t K μ : ℝ} {ω η ξ : State}

theorem Agree.corr_eq (ha : Agree t K μ) (h : Minimizes t K μ ω) (k : Minimizes t K μ η) :
    corr ω = corr η := by
  funext x y
  exact ha ω η h k [(x,true),(y,false)] (by simp [charge])

theorem Agree.condensate_eq (ha : Agree t K μ) (h : Minimizes t K μ ω) (k : Minimizes t K μ η) :
    condensate ω = condensate η := by
  simp only [condensate,window,ha.corr_eq h k]

theorem Agree.radius (ha : Agree t K μ) (h : Minimizes t K μ ω) (k : Extremal t K μ η) :
    ‖amplitude η‖ = Real.sqrt (condensate ω) := by
  rw [ha.condensate_eq h k.1,k.condensed,Real.sqrt_sq (norm_nonneg _)]

theorem Extremal.match_phase (ha : ∀ w, charge w = 0 → ω w = η w)
    (h : Extremal t K μ ω) (k : Extremal t K μ η)
    (hn : amplitude ω ≠ 0) (he : amplitude ω = amplitude η) : ω = η := by
  have hp (c : Bool) : ω [(0,c)] = η [(0,c)] ∧ ω [(0,c)] ≠ 0 := by
    cases c
    · exact ⟨he,hn⟩
    · rw [creation_amplitude h.1.1.1,creation_amplitude k.1.1.1,← he]
      exact ⟨rfl,(map_ne_zero _).mpr hn⟩
  suffices ∀ n : ℕ, ∀ w : Word Cell, (diff w).natAbs ≤ n → ω w = η w by
    exact funext fun w => this _ w le_rfl
  intro n
  induction n with
  | zero =>
    intro w hw
    exact ha w (show diff w = 0 by omega)
  | succ n ih =>
    intro w hw
    by_cases h0 : diff w = 0
    · exact ha w h0
    let c := decide (diff w < 0)
    have hb : (diff w + diff [(0,c)]).natAbs ≤ n := by
      by_cases hv : diff w < 0
      · rw [show diff [(0,c)] = 1 by rw [show c = true by simp [c,hv]]; rfl]
        omega
      · rw [show diff [(0,c)] = -1 by rw [show c = false by simp [c,hv]]; rfl]
        omega
    have hd (x : Cell) : ω (w ++ plane.word x [(0,c)]) = η (w ++ plane.word x [(0,c)]) := by
      apply ih
      rw [diff_add,Shifts.word,diff_relabel]
      exact hb
    have hl := h.ergodic.cluster w [(0,c)]
    simp only [hd] at hl
    have hr := tendsto_nhds_unique hl (k.ergodic.cluster w [(0,c)])
    rw [← (hp c).1] at hr
    exact mul_right_cancel₀ (hp c).2 hr

theorem Agree.phase_unique (ha : Agree t K μ) (h : Extremal t K μ ω) (k : Extremal t K μ η)
    (hn : amplitude ω ≠ 0) (he : amplitude ω = amplitude η) : ω = η :=
  Extremal.match_phase (ha _ _ h.1 k.1) h k hn he

theorem Agree.circle (ha : Agree t K μ) (h : Minimizes t K μ ω) (hc : 0 < condensate ω) :
    Set.BijOn amplitude {η | Extremal t K μ η} (Metric.sphere 0 (Real.sqrt (condensate ω))) := by
  have hn (η : State) (hη : Extremal t K μ η) : amplitude η ≠ 0 :=
    norm_pos_iff.mp ((ha.radius h hη).symm ▸ Real.sqrt_pos.mpr hc)
  refine ⟨?_,?_,?_⟩
  · intro η hη
    rw [Metric.mem_sphere,dist_zero_right]
    exact ha.radius h hη
  · intro η hη ξ hξ he
    exact ha.phase_unique hη hξ (hn _ hη) he
  · intro z hz
    obtain ⟨η,hη⟩ := extreme_exists t K μ
    rw [Metric.mem_sphere,dist_zero_right] at hz
    have hu : ‖z / amplitude η‖ = 1 := by
      rw [norm_div,hz,ha.radius h hη,div_self (Real.sqrt_pos.mpr hc).ne']
    refine ⟨_,hη.phase hu,?_⟩
    rw [phase_amplitude,div_mul_cancel₀ _ (hn _ hη)]

theorem Agree.real_order (ha : Agree t K μ) (h : Minimizes t K μ ω) (hc : 0 < condensate ω) :
    ∃ η, Extremal t K μ η ∧ amplitude η = (Real.sqrt (condensate ω) : ℂ) := by
  apply (ha.circle h hc).2.2
  simp [abs_of_nonneg (Real.sqrt_nonneg (condensate ω))]

end PhaseCircle

section Maximum

variable {t K μ : ℝ} {ω η : State}

theorem continuous_transverse : Continuous transverse := by unfold transverse; fun_prop

theorem transverse_eq (h : Local ω) : transverse ω = 2 * (amplitude ω).re := by
  rw [transverse, creation_amplitude h, Complex.add_re, Complex.conj_re, amplitude]
  ring

theorem transverse_mid (ω η ξ : State) (h : Mid ξ ω η) :
    transverse ξ = (transverse ω + transverse η)/2 := by
  rw [← h.eq]
  simp only [transverse,Pi.add_apply,Pi.smul_apply,Complex.add_re,Complex.smul_re,smul_eq_mul]
  ring

theorem M_attained (t K μ : ℝ) :
    ∃ ω, Extremal t K μ ω ∧ transverse ω = M t K μ ∧
      ∀ η, Minimizes t K μ η → transverse η ≤ transverse ω := by
  obtain ⟨u,hu⟩ := ti_exists t K μ
  obtain ⟨η,hη,hmax⟩ := (min_compact t K μ).exists_isMaxOn ⟨u,hu⟩
    continuous_transverse.continuousOn
  obtain ⟨ω,hw,hle,he⟩ := peak (min_compact t K μ) hη continuous_transverse transverse_mid
  have hb : ∀ ξ, Minimizes t K μ ξ → transverse ξ ≤ transverse ω :=
    fun _ hξ => (hmax hξ).trans hle
  refine ⟨ω,⟨hw,fun _ _ hv hz hm => he _ hv _ hz hm⟩,?_,hb⟩
  symm
  apply IsGreatest.csSup_eq
  refine ⟨⟨ω,hw,rfl⟩,?_⟩
  rintro _ ⟨ξ,hξ,rfl⟩
  exact hb _ hξ

theorem Minimizes.le_M (h : Minimizes t K μ ω) : transverse ω ≤ M t K μ := by
  obtain ⟨η,_,he,hb⟩ := M_attained t K μ
  exact (hb _ h).trans_eq he

theorem M_nonneg (t K μ : ℝ) : 0 ≤ M t K μ := by
  obtain ⟨ω,h,hs⟩ := symmetric_exists t K μ
  have he := h.le_M
  rw [transverse_eq h.1.1,amplitude,hs _ (by decide)] at he
  simpa using he

theorem Minimizes.amplitude_le_M (h : Minimizes t K μ ω) :
    2 * ‖amplitude ω‖ ≤ M t K μ := by
  by_cases hn : amplitude ω = 0
  · simpa [hn] using M_nonneg t K μ
  let z : ℂ := (‖amplitude ω‖ : ℂ) / amplitude ω
  have hz : ‖z‖ = 1 := by
    unfold z
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr hn)]
  have he := (h.phase hz).le_M
  rw [transverse_eq (h.phase hz).1.1, phase_amplitude, show z * amplitude ω =
    (‖amplitude ω‖ : ℂ) from div_mul_cancel₀ _ hn, Complex.ofReal_re] at he
  exact he

theorem maximal_condensate (t K μ : ℝ) :
    ∃ ω, Extremal t K μ ω ∧ transverse ω = M t K μ ∧
      condensate ω = (M t K μ)^2/4 := by
  obtain ⟨ω,h,he,_⟩ := M_attained t K μ
  refine ⟨ω,h,he,?_⟩
  rw [transverse_eq h.1.1.1] at he
  have ha : 2 * ‖amplitude ω‖ = M t K μ :=
    le_antisymm h.1.amplitude_le_M (by linarith [Complex.re_le_norm (amplitude ω)])
  rw [h.condensed,← ha]
  ring

theorem Agree.M_sq (ha : Agree t K μ) (h : Minimizes t K μ ω) :
    condensate ω = (M t K μ)^2/4 := by
  obtain ⟨η,k,_,he⟩ := maximal_condensate t K μ
  exact (ha.condensate_eq h k.1).trans he

theorem Agree.classify (ha : Agree t K μ) (h : Minimizes t K μ ω) (hm : 0 < M t K μ) :
    Set.BijOn amplitude {η | Extremal t K μ η} (Metric.sphere 0 (M t K μ / 2)) := by
  have he : condensate ω = (M t K μ / 2)^2 := by rw [ha.M_sq h]; ring
  have hc : 0 < condensate ω := by rw [he]; positivity
  simpa only [he, Real.sqrt_sq (by positivity : 0 ≤ M t K μ / 2)] using ha.circle h hc

end Maximum

section BoxLimit

variable {t K μ : ℝ} {ω : State}

theorem box_eventually (ht : 0 < t) {s : Set State} (hs : IsOpen s)
    (h : ∀ ω, Minimizes t K μ ω → ω ∈ s) :
    ∀ᶠ L in atTop, ∀ ψ, Ground t K μ L ψ → inBox L ψ ∈ s := by
  by_contra he
  rw [not_eventually] at he
  obtain ⟨L,hL,hf⟩ := exists_seq_forall_of_frequently he
  push Not at hf
  choose ψ hψ hn using hf
  obtain ⟨η,hη,u,_,hu⟩ := bulk_subseq L ψ hL hψ
  obtain ⟨n,hmem⟩ := (hu.eventually (hs.mem_nhds (h _ (bulk_minimizes ht hη)))).exists
  exact hn _ hmem

theorem box_neutral (ht : 0 < t) (ha : Agree t K μ) (h : Minimizes t K μ ω)
    (w : Word Cell) (hw : charge w = 0) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ L in atTop, ∀ ψ, Ground t K μ L ψ → dist (inBox L ψ w) (ω w) < ε := by
  refine box_eventually (s := {η | dist (η w) (ω w) < ε}) ht
    (isOpen_lt ((continuous_apply _).dist continuous_const) continuous_const) ?_
  intro η hη
  change dist (η w) (ω w) < ε
  rwa [ha η ω hη h w hw,dist_self]

end BoxLimit

end XY.Square
