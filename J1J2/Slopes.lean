module

public import J1J2.Physical
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix

variable {ω ξ : State} {t g η ξ' : ℝ} {ι : Type} {l : Filter ι}
  {u v w : ι → ℝ} {s : ι → State}

/-- The anisotropy derivative includes both diagonal bonds with coefficient g. -/
def zRate (g : ℝ) (ω : State) := physical 0 1 g ω

theorem physical_cont :
    Continuous (fun p : ℝ × ℝ × ℝ × State => physical p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  unfold physical bondMean pair joint
  fun_prop

theorem physical_limit (ht : Tendsto u l (𝓝 t)) (hr : Tendsto v l (𝓝 η))
    (hg : Tendsto w l (𝓝 g)) (hs : Tendsto s l (𝓝 ω)) :
    Tendsto (fun i => physical (u i) (v i) (w i) (s i)) l (𝓝 (physical t η g ω)) :=
  physical_cont.continuousAt.tendsto.comp (ht.prodMk_nhds (hr.prodMk_nhds (hg.prodMk_nhds hs)))

theorem ground_limit [l.NeBot] (ht : Tendsto u l (𝓝 t)) (hr : Tendsto v l (𝓝 η))
    (hg : Tendsto w l (𝓝 g)) (hs : Tendsto s l (𝓝 ω))
    (h : ∀ᶠ i in l, Ground (u i) (v i) (w i) (s i)) : Ground t η g ω := by
  refine ⟨Square.ti_compact.isClosed.mem_of_tendsto hs (h.mono fun _ hi => hi.1),fun ξ hξ => ?_⟩
  exact le_of_tendsto_of_tendsto (physical_limit ht hr hg hs)
    (physical_limit ht hr hg tendsto_const_nhds) (h.mono fun _ hi => hi.2 _ hξ)

theorem physical_affine (t g η ξ' : ℝ) (ω : State) :
    physical t ξ' g ω = physical t η g ω + (ξ'-η)*zRate g ω := by
  simp only [zRate,physical,bondMean,Fintype.sum_bool]
  ring

theorem ground_compact (t η g : ℝ) : IsCompact {ω | Ground t η g ω} := by
  have hc : Continuous (physical t η g) := by unfold physical bondMean pair joint; fun_prop
  simp only [Ground,Set.ofPred_and]
  exact Square.ti_compact.inter_right (closed_all fun _ => closed_all fun _ =>
    isClosed_le hc continuous_const)

theorem rate_cont (g : ℝ) : Continuous (zRate g) := by
  unfold zRate physical bondMean pair joint
  fun_prop

theorem near_rate {P : ℝ → Prop} (hP : IsOpen {y | P y})
    (h : ∀ ω, Ground (1/2) η g ω → P (zRate g ω)) :
    ∀ᶠ x in 𝓝 η, ∀ ω, Ground (1/2) x g ω → P (zRate g ω) := by
  by_contra hn
  rw [not_eventually] at hn
  obtain ⟨x,hx,hb⟩ := exists_seq_forall_of_frequently hn
  simp only [not_forall,exists_prop] at hb
  choose f hf he using hb
  obtain ⟨ω,_,j,hj,hw⟩ := Square.ti_compact.tendsto_subseq (x:=f) (fun n => (hf n).1)
  have hm := ground_limit tendsto_const_nhds (hx.comp hj.tendsto_atTop) tendsto_const_nhds hw
    (Eventually.of_forall fun n => hf (j n))
  have hl := (rate_cont g).continuousAt.tendsto.comp hw
  obtain ⟨n,hn'⟩ := (hl.eventually (hP.mem_nhds (h ω hm))).exists
  exact he (j n) hn'

theorem support_line (h : Ground (1/2) η g ω) (x : ℝ) :
    energyDensity g x ≤ energyDensity g η + (x-η)*zRate g ω := by
  obtain ⟨v,hv⟩ := physical_exists (1/2) x g
  rw [← hv.value,← h.value,← physical_affine]
  exact hv.2 _ h.1

theorem right_sandwich (h : Ground (1/2) η g ω) (h' : Ground (1/2) ξ' g ξ)
    (hlt : η < ξ') :
    zRate g ξ ≤ slope (energyDensity g) η ξ' ∧ slope (energyDensity g) η ξ' ≤ zRate g ω := by
  rw [slope_def_field,le_div_iff₀ (sub_pos.mpr hlt),div_le_iff₀ (sub_pos.mpr hlt)]
  constructor <;> linarith only [support_line h ξ',support_line h' η]

theorem left_deriv (h : Ground (1/2) η g ω)
    (hm : ∀ u, Ground (1/2) η g u → zRate g u ≤ zRate g ω) :
    HasDerivWithinAt (energyDensity g) (zRate g ω) (Set.Iic η) η := by
  rw [← hasDerivWithinAt_Iio_iff_Iic,hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun b hb => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with x hx
    obtain ⟨ξ,hξ⟩ := physical_exists (1/2) x g
    rw [slope_comm]
    exact ha.trans_le (right_sandwich hξ h hx).1
  · have he := near_rate (P := fun y => y < b) isOpen_Iio
      (fun u hu => (hm u hu).trans_lt hb)
    filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds] with x hx he'
    obtain ⟨ξ,hξ⟩ := physical_exists (1/2) x g
    rw [slope_comm]
    exact (right_sandwich hξ h hx).2.trans_lt (he' ξ hξ)

theorem right_deriv (h : Ground (1/2) η g ω)
    (hm : ∀ u, Ground (1/2) η g u → zRate g ω ≤ zRate g u) :
    HasDerivWithinAt (energyDensity g) (zRate g ω) (Set.Ici η) η := by
  rw [← hasDerivWithinAt_Ioi_iff_Ici,hasDerivWithinAt_iff_tendsto_slope' (by simp)]
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun b hb => ?_⟩
  · have he := near_rate (P := fun y => a < y) isOpen_Ioi
      (fun u hu => ha.trans_le (hm u hu))
    filter_upwards [self_mem_nhdsWithin,he.filter_mono nhdsWithin_le_nhds] with x hx he'
    obtain ⟨ξ,hξ⟩ := physical_exists (1/2) x g
    exact (he' ξ hξ).trans_le (right_sandwich h hξ hx).1
  · filter_upwards [self_mem_nhdsWithin] with x hx
    obtain ⟨ξ,hξ⟩ := physical_exists (1/2) x g
    exact (right_sandwich h hξ hx).2.trans_lt hb

theorem envelope (g η : ℝ) :
    ∃ u v, Ground (1/2) η g u ∧ Ground (1/2) η g v ∧
      (∀ ω, Ground (1/2) η g ω → zRate g v ≤ zRate g ω ∧ zRate g ω ≤ zRate g u) ∧
      HasDerivWithinAt (energyDensity g) (zRate g u) (Set.Iic η) η ∧
      HasDerivWithinAt (energyDensity g) (zRate g v) (Set.Ici η) η := by
  have hc := ground_compact (1/2) η g
  have hn : {ω | Ground (1/2) η g ω}.Nonempty := physical_exists (1/2) η g
  obtain ⟨u,hu,hu'⟩ := hc.exists_isMaxOn hn (rate_cont g).continuousOn
  obtain ⟨v,hv,hv'⟩ := hc.exists_isMinOn hn (rate_cont g).continuousOn
  exact ⟨u,v,hu,hv,fun _ h => ⟨hv' h,hu' h⟩,
    left_deriv hu (fun _ h => hu' h),right_deriv hv (fun _ h => hv' h)⟩

end FrustratedXXZ
