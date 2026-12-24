module

public import J1J2.RelativeGap
public import J1J2.BoxSmooth

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix

open Neel
variable {ω u v : State} {g K t D a b : ℝ}

/-- Averaging the three spin axes places the finite-volume limiting
slope in the middle third of the two thermodynamic derivatives. -/
theorem thirds (g : ℝ) :
    jump g / 3 ≤ leftRate g - energyDensity g 1 / 3 ∧
    jump g / 3 ≤ energyDensity g 1 / 3 - rightRate g := by
  obtain ⟨u,v,hu,hv,hl,hr,h⟩ := rate_range g
  have hs : jump g = leftRate g-rightRate g := rfl
  have ha := sum_rate hu.1 g
  have hb := sum_rate hv.1 g
  rw [hu.value] at ha
  rw [hv.value] at hb
  constructor
  · linarith only [hb,hs,hr,(h _ hv.swap_x).2,(h _ hv.swap_y).2]
  linarith only [ha,hs,hl,(h _ hu.swap_x).1,(h _ hu.swap_y).1]

theorem secants (g a b : ℝ) (ha : a < 1) (hb : 1 < b) :
    jump g ≤ slope (energyDensity g) a 1 - slope (energyDensity g) 1 b := by
  obtain ⟨p,q,hp,hq,hl,hr,_⟩ := rate_range g
  obtain ⟨u,hu⟩ := physical_exists (1/2) a g
  obtain ⟨v,hv⟩ := physical_exists (1/2) b g
  change leftRate g - rightRate g ≤ _
  rw [hl,hr]
  exact sub_le_sub (right_sandwich hu hp ha).1 (right_sandwich hq hv hb).2

theorem sweep_gap (h : 81/10000 ≤ radiusSq) :
    0 < jump 0 ∧ ∃ c : ℝ, 0 < c ∧ c ≤ 1/4 ∧ ∀ g, 0 ≤ g → g ≤ c →
      jump 0 / 6 ≤ leftRate g - energyDensity g 1 / 3 ∧
      jump 0 / 6 ≤ energyDensity g 1 / 3 - rightRate g ∧
      ∀ a b, a < 1 → 1 < b →
        jump 0 / 2 ≤ slope (energyDensity g) a 1 - slope (energyDensity g) 1 b ∧
        ∀ u v, Ground (1/2) a g u → Ground (1/2) b g v →
          jump 0 / 2 ≤ zRate g u - zRate g v := by
  obtain ⟨hj,c,hc,hc',hp⟩ := calibration_gap h
  refine ⟨hj,c,hc,hc',fun g hg hu => ?_⟩
  have hjg := (hp g hg hu).1
  obtain ⟨h₁,h₂⟩ := thirds g
  refine ⟨by linarith only [hjg,h₁], by linarith only [hjg,h₂],fun a b ha hb => ?_⟩
  refine ⟨hjg.trans (secants g a b ha hb),fun u v h₃ h₄ => hjg.trans ?_⟩
  exact sub_le_sub (left_compare h₃ ha) (right_compare h₄ hb)

end FrustratedXXZ
