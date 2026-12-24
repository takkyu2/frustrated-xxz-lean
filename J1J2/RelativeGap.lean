module

public import J1J2.Selection

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix

open Neel
variable {ω u v : State} {g K t D a b : ℝ}

theorem calibration_gap (hr : 81/10000 ≤ radiusSq) :
    0 < jump 0 ∧ ∃ c : ℝ, 0 < c ∧ c ≤ 1/4 ∧ ∀ g, 0 ≤ g → g ≤ c →
      jump 0 / 2 ≤ jump g ∧
      ∃ u v, Ground (1/2) 1 g u ∧ Ground (1/2) 1 g v ∧
        bX u = 0 ∧ bZ u = 0 ∧ bX v = 0 ∧ bY v = 0 ∧
        bY u = bZ v ∧ 1/125 ≤ bZ v ∧ jump 0 / 2 ≤ zRate g u - zRate g v := by
  have hp : 0 < radiusSq := by linarith
  obtain ⟨D,hD⟩ := calibration hp
  have hj := jump_pos hp
  let ε := min (jump 0/4) (D/20000)
  have hd := hD.pos
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨c,hc,hc',h⟩ := hD.stable he
  refine ⟨hj,c,hc,hc',fun g hg hu => ?_⟩
  obtain ⟨u,v,ha,hb,hz,hx,hi,hj',hv⟩ := two_axes hg (by linarith)
  have h₁ := h g hg hu 1 (by simp; exact hc.le)
  have ht := abs_lt.mp (h₁ _ ha).1
  have hs := abs_lt.mp (h₁ _ hb).2
  have hw := abs_lt.mp (h₁ _ hb).1
  rw [hz,mul_zero] at ht
  rw [hi,hj',zero_add,mul_zero] at hs
  have he' : ε ≤ jump 0/4 := min_le_left _ _
  have hm : leftRate 0 - rightRate 0 = jump 0 := rfl
  have hl : jump 0 / 2 ≤ zRate g u - zRate g v := by linarith only [ht,hs,he',hm]
  obtain ⟨_,_,_,_,_,_,hh⟩ := rate_range g
  refine ⟨?_,u,v,ha,hb,hx,hz,hi,hj',hv.symm,?_,hl⟩
  · change jump 0 / 2 ≤ leftRate g-rightRate g
    linarith only [hl,(hh u ha).2,(hh v hb).1]
  · apply le_of_mul_le_mul_left _ hd
    have he'' : ε ≤ D/20000 := min_le_right _ _
    linarith only [hs,hw,hm,he'',hD.jump_eq,mul_le_mul_of_nonneg_left hr hd.le]

theorem rates_continuous (hr : 0 < radiusSq) :
    Tendsto leftRate (𝓝[≥] 0) (𝓝 (leftRate 0)) ∧
    Tendsto rightRate (𝓝[≥] 0) (𝓝 (rightRate 0)) ∧
    Tendsto jump (𝓝[≥] 0) (𝓝 (jump 0)) := by
  obtain ⟨D,hD⟩ := calibration hr
  have hp (ε : ℝ) (he : 0 < ε) :
      ∀ᶠ g in 𝓝[≥] (0:ℝ), dist (leftRate g) (leftRate 0) < ε ∧
        dist (rightRate g) (rightRate 0) < ε ∧ dist (jump g) (jump 0) < ε := by
    obtain ⟨c,hc,_,h⟩ := hD.near he
    filter_upwards [self_mem_nhdsWithin,(gt_mem_nhds hc : Set.Iio c ∈ 𝓝 0)
      |> mem_nhdsWithin_of_mem_nhds] with g hg hu
    have ht := h g hg (le_of_lt hu)
    simpa only [Real.dist_eq] using And.intro ht.1 (And.intro ht.2.1 ht.2.2.1)
  refine ⟨Metric.tendsto_nhds.mpr fun ε he => (hp ε he).mono fun _ h => h.1,
    Metric.tendsto_nhds.mpr fun ε he => (hp ε he).mono fun _ h => h.2.1,
    Metric.tendsto_nhds.mpr fun ε he => (hp ε he).mono fun _ h => h.2.2⟩

end FrustratedXXZ
