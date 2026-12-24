module

public import J1J2.ReferencePoint

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix

variable {ω : State} {D g t K : ℝ}

/-- Left minus right anisotropy derivative at fixed diagonal coupling g. -/
def jump (g : ℝ) :=
  derivWithin (energyDensity g) (Set.Iic 1) 1 - derivWithin (energyDensity g) (Set.Ici 1) 1

theorem jump_floor (h : Ground (1/2) 1 g ω) :
    3*zRate g ω - physical (1/2) 1 g ω ≤ 3*jump g := by
  obtain ⟨u,v,_,_,he,hl,hr⟩ := envelope g 1
  rw [jump,hl.derivWithin (uniqueDiffWithinAt_Iic _),hr.derivWithin (uniqueDiffWithinAt_Ici _),
    ← sum_rate h.1]
  linarith only [(he _ h).2,(he _ h).1,(he _ h.swap_x).1,(he _ h.swap_y).1]

def dev (g : ℝ) (ω : State) := 3*zRate g ω - physical (1/2) 1 g ω

theorem dev_limit {ι : Type} {l : Filter ι} {v : ι → State} {s : ι → ℝ}
    (hv : Tendsto v l (𝓝 ω)) (hg : Tendsto s l (𝓝 g)) :
    Tendsto (fun i => dev (s i) (v i)) l (𝓝 (dev g ω)) :=
  ((physical_limit tendsto_const_nhds tendsto_const_nhds hg hv).const_mul 3).sub
    (physical_limit tendsto_const_nhds tendsto_const_nhds hg hv)

/-- Uniform positivity of the isotropic bond-energy deviation for minimizers with bZ = 0
at small diagonal coupling g, established by compactness and Bragg continuity without finite-box uniqueness. -/
theorem dev_stable (hr : 0 < radiusSq) (hd : 0 < D)
    (he : ∀ ξ, Ground (1/2) 1 0 ξ → dev 0 ξ = D * (radiusSq - 3*bZ ξ)) :
    ∀ᶠ g in 𝓝[≥] (0:ℝ), ∀ ω, Ground (1/2) 1 g ω → bZ ω = 0 → D*radiusSq/2 < dev g ω := by
  by_contra hn
  rw [not_eventually] at hn
  obtain ⟨g,hg,hfail⟩ := exists_seq_forall_of_frequently hn
  simp only [not_forall,exists_prop,not_lt] at hfail
  choose v hv hvz hvd using hfail
  obtain ⟨ω,_,j,hj,hw⟩ := Square.ti_compact.tendsto_subseq (x:=v) (fun i => (hv i).1)
  have hs := hg.comp hj.tendsto_atTop
  have hl := hs.mono_right nhdsWithin_le_nhds
  have hm := ground_limit tendsto_const_nhds tendsto_const_nhds hl hw
    (Eventually.of_forall fun i => hv (j i))
  have hz := longitudinal_continuity hw hm.1 (tendsto_const_nhds (x := (1/2:ℝ)))
    (tendsto_const_nhds (x := (1:ℝ))) hl (by norm_num) (by norm_num)
    ((hs.eventually self_mem_nhdsWithin).mono fun i hi =>
      ⟨by norm_num,by norm_num,hi,hv (j i)⟩)
  have hz' : bZ ω = 0 := tendsto_nhds_unique hz (tendsto_const_nhds.congr
    fun i => (hvz (j i)).symm)
  have hb : dev 0 ω ≤ D*radiusSq/2 := le_of_tendsto (dev_limit hw hl)
    (Eventually.of_forall fun i => hvd (j i))
  rw [he ω hm,hz',mul_zero,sub_zero] at hb
  linarith only [hb,mul_pos hd hr]

theorem small_interval {P : ℝ → Prop} (h : ∀ᶠ g in 𝓝[≥] (0:ℝ), P g) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1/4 ∧ ∀ g, 0 ≤ g → g ≤ c → P g := by
  obtain ⟨r,hr,hh⟩ := Metric.mem_nhdsWithin_iff.mp h
  refine ⟨min (r/2) (1/4),by positivity,min_le_right _ _,fun g hg hgu => ?_⟩
  apply hh
  refine ⟨?_,hg⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hg]
  linarith only [hr,hgu.trans (min_le_left _ _)]

theorem jump_of_reference (hr : 0 < radiusSq) :
    ∃ c δ : ℝ, 0 < c ∧ c ≤ 1/4 ∧ 0 < δ ∧ ∀ g, 0 ≤ g → g ≤ c → δ ≤ jump g := by
  obtain ⟨D,hd,he⟩ := gap_source hr
  obtain ⟨c,hc,hcu,hg⟩ := small_interval (dev_stable hr hd he)
  refine ⟨c,D*radiusSq/6,hc,hcu,by positivity,fun g h0 hu => ?_⟩
  obtain ⟨ω,hw,hz⟩ := ground_zero_z g
  have hl := hg g h0 hu ω hw hz
  unfold dev at hl
  linarith only [hl,jump_floor hw]

end FrustratedXXZ
