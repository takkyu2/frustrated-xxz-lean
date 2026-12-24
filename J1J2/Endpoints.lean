module

public import J1J2.Stability
public import XXZ.RebateOrder

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix

variable {g η : ℝ}

theorem plane_endpoint :
    ∀ᶠ g in 𝓝[≥] (0:ℝ), ∀ K ∈ Set.Icc (0:ℝ) (89/200), ∀ ω, TI ω →
      Ground (1/2) K g ω → 1/1000 ≤ bX ω + bY ω := by
  apply compact_stability
  intro K ω r y v hK hw hr hy hv h
  simp only [not_forall,exists_prop,not_le] at h
  have hh (n) := (h n).2.2.2.1
  have hm := ground_limit tendsto_const_nhds hy hr hv (Eventually.of_forall hh)
  have ht := plane_continuity hv hw (tendsto_const_nhds (x:=(1/2:ℝ))) hy hr
    (by norm_num) (by norm_num)
    (Eventually.of_forall fun i => ⟨by norm_num,(h i).2.1.1,(h i).1,hh i⟩)
  have hle : bX ω + bY ω ≤ 1/1000 :=
    le_of_tendsto ht (Eventually.of_forall fun i => (h i).2.2.2.2.le)
  rw [hm.plane_eq (by norm_num) hK.1] at hle
  exact ((Rebate.small (t:=1/2) (by norm_num) hK.1 (by linarith [hK.2])).2.1 _ hm.reference).not_ge hle

theorem axis_endpoint :
    ∀ᶠ g in 𝓝[≥] (0:ℝ), ∀ t ∈ Set.Icc (0:ℝ) (50/133), ∀ ω, TI ω →
      Ground t 1 g ω → 1/2000 ≤ bZ ω := by
  apply compact_stability
  intro t ω r y v ht hw hr hy hv h
  simp only [not_forall,exists_prop,not_le] at h
  have hh (n) := (h n).2.2.2.1
  have hm := ground_limit hy tendsto_const_nhds hr hv (Eventually.of_forall hh)
  have hp := longitudinal_continuity hv hw hy (tendsto_const_nhds (x:=(1:ℝ))) hr
    (by norm_num) (by norm_num)
    (Eventually.of_forall fun i => ⟨(h i).2.1.1,by norm_num,(h i).1,hh i⟩)
  have hle : bZ ω ≤ 1/2000 := le_of_tendsto hp (Eventually.of_forall fun i => (h i).2.2.2.2.le)
  rcases ht.1.eq_or_lt with he|he
  · subst t
    have hl := strong_axis le_rfl (by norm_num) le_rfl (by norm_num) hm (by norm_num)
    linarith only [hl,hle]
  rw [bz_eq hw] at hle
  exact (Rebate.large he (by linarith [ht.2]) hm.reference).not_ge hle

/-- Néel order persists on both outer anisotropy intervals across a common positive interval in g,
requiring no input about the isotropic ground state. -/
theorem endpoints :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1/4 ∧ ∀ g, 0 ≤ g → g ≤ c → ∀ η, 0 ≤ η →
      ∀ ω, Ground (1/2) η g ω →
        (η ≤ 89/200 → 1/1000 ≤ bX ω + bY ω) ∧ (133/100 ≤ η → 1/2000 ≤ bZ ω) := by
  obtain ⟨c,hc,hcu,h⟩ := small_interval (plane_endpoint.and axis_endpoint)
  refine ⟨c,hc,hcu,fun g h0 hu η he ω hw => ⟨fun hl => (h g h0 hu).1 _ ⟨he,hl⟩ _ hw.1 hw,?_⟩⟩
  intro hl
  have hp : 0 < η := by linarith
  have ht : (1/2)/η ≤ 50/133 := (div_le_iff₀ hp).mpr (by linarith)
  exact (h g h0 hu).2 _ ⟨by positivity,ht⟩ _ hw.1 (hw.rescale hp)

end FrustratedXXZ
