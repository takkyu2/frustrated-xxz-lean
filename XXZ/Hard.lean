module

public import XXZ.Star
public import XXZ.Plateau

/-!
# The hard-square variational problem and the large-repulsion pressure limit
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

variable {t K μ : ℝ} {ω η : State}

theorem energy_kinetic (t K μ : ℝ) (ω : State) :
    -densityEnergy t K μ ω = t * kinetic ω + μ * rho ω - K * pairs ω := by
  unfold densityEnergy kinetic
  ring

theorem kinetic_continuous : Continuous kinetic := by unfold kinetic corr; fun_prop

theorem kinetic_le_four (h : TI ω) : |kinetic ω| ≤ 4 := by
  have hx := oneBody_bound h.1 (step false)
  have hy := oneBody_bound h.1 (step true)
  simp only [kinetic,Fintype.sum_bool]
  unfold oneBody at hx hy
  rw [abs_le]
  constructor <;> linarith [(abs_le.mp hx).1,(abs_le.mp hx).2,(abs_le.mp hy).1,(abs_le.mp hy).2]

theorem HardSquare.pair_eq (h : HardSquare ω) : pairs ω = 0 := (hard_iff.mp h).2

theorem cb_floor (t K μ : ℝ) : μ / 2 ≤ pressure t K μ := by
  obtain ⟨ω,h⟩ := ti_exists t K μ
  have he := neg_le_neg (h.2 cbState cb_invariant)
  rw [h.pressure,neg_neg,energy_kinetic,cb_density,cb_kinetic,cb_hard.pair_eq] at he
  linarith

def ratios := {r | ∃ ω, HardSquare ω ∧ 0 < defect ω ∧ r = kinetic ω / defect ω}

theorem ratios_zero : (0:ℝ) ∈ ratios := by
  refine ⟨emptyState,empty_state,?_,?_⟩ <;> norm_num [defect,empty_density,empty_kinetic]

theorem ratios_bound : ∀ r ∈ ratios, r ≤ 8/3 := by
  rintro _ ⟨ω,h,hp,rfl⟩
  exact (div_le_iff₀ hp).mpr h.kinetic_bound

theorem Csquare_range : 0 ≤ Csquare ∧ Csquare ≤ 8/3 :=
  ⟨le_csSup (s := ratios) ⟨_,ratios_bound⟩ ratios_zero,
    csSup_le (s := ratios) ⟨_,ratios_zero⟩ ratios_bound⟩

theorem HardSquare.upper (h : HardSquare ω) : kinetic ω ≤ Csquare * defect ω := by
  rcases h.defect_nonneg.eq_or_lt with h0|hp
  · have he := h.kinetic_bound
    rw [← h0,mul_zero] at he ⊢
    exact he
  exact (div_le_iff₀ hp).mp (le_csSup (s := ratios) ⟨_,ratios_bound⟩ ⟨ω,h,hp,rfl⟩)

theorem hard_compact : IsCompact {ω | HardSquare ω} := by
  simp only [hard_iff,Set.ofPred_and]
  exact ti_compact.inter_right (isClosed_eq continuous_pairs continuous_const)

theorem hard_attained (t μ : ℝ) : ∃ ω, HardSquare ω ∧
    hardPressure t μ = t * kinetic ω + μ * rho ω ∧
    ∀ η, HardSquare η → t * kinetic η + μ * rho η ≤ hardPressure t μ := by
  have hc : Continuous (fun ω => t * kinetic ω + μ * rho ω) :=
    (continuous_const.mul kinetic_continuous).add (continuous_const.mul continuous_rho)
  obtain ⟨ω,h,hm⟩ := hard_compact.exists_isMaxOn ⟨_,cb_hard⟩ hc.continuousOn
  have he : hardPressure t μ = t * kinetic ω + μ * rho ω := by
    apply IsGreatest.csSup_eq
    refine ⟨⟨ω,h,rfl⟩,?_⟩
    rintro _ ⟨η,hη,rfl⟩
    exact hm hη
  exact ⟨ω,h,he,fun _ hη => (hm hη).trans_eq he.symm⟩

theorem HardSquare.trial (h : HardSquare ω) (t μ : ℝ) :
    t * kinetic ω + μ * rho ω ≤ hardPressure t μ := by
  obtain ⟨_,_,_,hb⟩ := hard_attained t μ
  exact hb ω h

theorem hard_floor (t μ : ℝ) : μ / 2 ≤ hardPressure t μ := by
  have he := cb_hard.trial t μ
  rw [cb_density,cb_kinetic] at he
  linarith

theorem hard_plateau_iff (ht : 0 < t) (μ : ℝ) :
    hardPressure t μ = μ/2 ↔ t * Csquare ≤ μ := by
  constructor
  · intro h
    rw [mul_comm,← le_div_iff₀ ht]
    apply csSup_le (s := ratios) ⟨_,ratios_zero⟩
    rintro _ ⟨ω,hw,hp,rfl⟩
    rw [div_le_div_iff₀ hp ht,defect]
    have he := hw.trial t μ
    rw [h] at he
    linarith
  · intro h
    obtain ⟨ω,hw,he,_⟩ := hard_attained t μ
    apply le_antisymm _ (hard_floor _ _)
    rw [he]
    have hb := (mul_le_mul_of_nonneg_left hw.upper ht.le).trans
      ((mul_assoc _ _ _).symm.le.trans (mul_le_mul_of_nonneg_right h hw.defect_nonneg))
    unfold defect at hb
    linarith

theorem uncompressed_floor (t K μ : ℝ) : hardPressure t μ ≤ pressure t K μ := by
  obtain ⟨ω,hw,he,_⟩ := hard_attained t μ
  obtain ⟨η,hη⟩ := ti_exists t K μ
  have hb := neg_le_neg (hη.2 _ hw.1)
  rwa [hη.pressure,neg_neg,energy_kinetic,hw.pair_eq,mul_zero,sub_zero,← he] at hb

theorem pressure_antitone (t μ : ℝ) : Antitone (fun K => pressure t K μ) := by
  intro A B hab
  obtain ⟨ω,h⟩ := ti_exists t B μ
  obtain ⟨η,k⟩ := ti_exists t A μ
  have hb := neg_le_neg (k.2 _ h.1)
  rw [k.pressure,neg_neg,energy_kinetic] at hb
  have he := energy_kinetic t B μ ω
  rw [h.pressure,neg_neg] at he
  linarith only [he,hb,mul_le_mul_of_nonneg_right hab (pairs_bounds h.1).1]


/-- A compact variational face selected by a nonnegative penalty. -/
theorem penalty_limit {f c : State → ℝ} {P : ℝ → ℝ} {a : ℝ}
    (hf : Continuous f) (hc : Continuous c) (hn : ∀ ω, TI ω → 0 ≤ c ω)
    (he : ∀ r, ∃ ω, TI ω ∧ P r = f ω - r * c ω)
    (ha : ∀ r, a ≤ P r) (hb : ∀ ω, TI ω → c ω = 0 → f ω ≤ a) :
    Tendsto P atTop (𝓝 a) := by
  apply tendsto_of_subseq_tendsto
  intro r hr
  choose z hz hval using fun n => he (r n)
  obtain ⟨ω,u,hω,hu,hw⟩ := ti_subseq hz
  have hr' := hr.comp hu.tendsto_atTop
  have htf := (hf.tendsto ω).comp hw
  have htc := (hc.tendsto ω).comp hw
  have hz0 : c ω = 0 := by
    apply le_antisymm _ (hn ω hω)
    apply le_of_tendsto_of_tendsto htc ((htf.sub_const a).div_atTop hr')
    filter_upwards [hr'.eventually (eventually_gt_atTop 0)] with i hi
    rw [le_div_iff₀ hi]
    change c (z (u i)) * r (u i) ≤ f (z (u i)) - a
    linarith only [hval (u i),ha (r (u i))]
  have hupper : ∀ᶠ i in atTop, P (r (u i)) ≤ f (z (u i)) := by
    filter_upwards [hr'.eventually (eventually_ge_atTop 0)] with i hi
    rw [hval]
    exact sub_le_self _ (mul_nonneg hi (hn _ (hz _)))
  have hfa : f ω = a := le_antisymm (hb ω hω hz0)
    (ge_of_tendsto htf (hupper.mono fun _ h => (ha _).trans h))
  rw [hfa] at htf
  exact ⟨u,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htf
    (Eventually.of_forall fun _ => ha _) hupper⟩

theorem hard_limit (t μ : ℝ) :
    Tendsto (fun K => pressure t K μ) atTop (𝓝 (hardPressure t μ)) := by
  apply penalty_limit (f := fun ω => t * kinetic ω + μ * rho ω) (c := pairs)
    ((continuous_const.mul kinetic_continuous).add (continuous_const.mul continuous_rho))
    continuous_pairs (fun _ h => (pairs_bounds h).1) _ (fun _ => uncompressed_floor _ _ _)
  · exact fun _ h he => (hard_iff.mpr ⟨h,he⟩).trial t μ
  intro K
  obtain ⟨ω,h⟩ := ti_exists t K μ
  exact ⟨ω,h.1,by simpa only [h.pressure,neg_neg] using energy_kinetic t K μ ω⟩

def faults (ω : State) := pairs ω + 1 - 2*rho ω

theorem faults_def (h : TI ω) : faults ω = (pairs ω + pairs (holes ω))/2 := by
  rw [faults,pairs_holes h]
  ring

theorem faults_nonneg (h : TI ω) : 0 ≤ faults ω := by
  rw [faults_def h]
  exact div_nonneg (add_nonneg (pairs_bounds h).1 (pairs_bounds h.holes).1) (by norm_num)

theorem faults_eq (h : TI ω) :
    faults ω = 0 ↔ HardSquare ω ∧ rho ω = 1/2 := by
  have he := faults_def h
  rw [hard_iff]
  constructor
  · intro hz
    have hp : pairs ω = 0 := by linarith [(pairs_bounds h).1,(pairs_bounds h.holes).1]
    unfold faults at hz
    exact ⟨⟨h,hp⟩,by linarith⟩
  · rintro ⟨⟨_,hp⟩,hρ⟩
    rw [faults,hp,hρ]
    norm_num

theorem center_energy (t K : ℝ) (h : Minimizes t K (2*K) ω) :
    pressure t K (2*K) - K = t * kinetic ω - K * faults ω := by
  have he := energy_kinetic t K (2*K) ω
  rw [h.pressure,neg_neg] at he
  rw [he,faults]
  ring

theorem center_limit (ht : 0 < t) :
    Tendsto (fun K => pressure t K (2*K) - K) atTop (𝓝 0) := by
  apply penalty_limit (f := fun ω => t * kinetic ω) (c := faults)
    (continuous_const.mul kinetic_continuous)
    ((continuous_pairs.add continuous_const).sub (continuous_const.mul continuous_rho))
    (fun _ h => faults_nonneg h)
  · intro K
    obtain ⟨ω,h⟩ := ti_exists t K (2*K)
    exact ⟨ω,h.1,center_energy t K h⟩
  · exact fun K => by linarith only [cb_floor t K (2*K)]
  · intro ω h he
    obtain ⟨hh,hρ⟩ := (faults_eq h).mp he
    have hb := hh.kinetic_bound
    rw [defect,hρ,sub_self,mul_zero] at hb
    exact mul_nonpos_of_nonneg_of_nonpos ht.le hb

end XY.Square
