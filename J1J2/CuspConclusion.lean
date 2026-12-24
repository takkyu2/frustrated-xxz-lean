module

public import J1J2.CuspEffective
public import J1J2.Sweep

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix Finset


/-- The limiting finite-volume slope stays strictly inside the subgradient
interval. The bound for the corner is numerical and does not involve
any auxiliary order parameter. -/
theorem explicit_jump (h : 81/10000 ≤ radiusSq) :
    (1/2:ℝ)^15144 ≤ jump 0 ∧
    ∃ c : ℝ, 0 < c ∧ c ≤ 1/4 ∧ ∀ g, 0 ≤ g → g ≤ c →
      (1/2:ℝ)^15145 ≤ jump g ∧ ¬ DifferentiableAt ℝ (energyDensity g) 1 ∧
      (1/2:ℝ)^15145 / 3 ≤ leftRate g - energyDensity g 1 / 3 ∧
      (1/2:ℝ)^15145 / 3 ≤ energyDensity g 1 / 3 - rightRate g ∧
      ∀ a b, a < 1 → 1 < b →
        (1/2:ℝ)^15145 ≤ slope (energyDensity g) a 1 - slope (energyDensity g) 1 b ∧
        ∀ u v, Ground (1/2) a g u → Ground (1/2) b g v →
          (1/2:ℝ)^15145 ≤ zRate g u - zRate g v := by
  obtain ⟨c,hc,hu,hw⟩ := CuspBound.effective h
  refine ⟨CuspBound.zero h,c,hc,hu,fun g hg hl => ?_⟩
  have hd := hw g hg hl
  have hh := div_le_div_of_nonneg_right hd (by norm_num : (0:ℝ) ≤ 3)
  refine ⟨hd,?_,hh.trans (thirds g).1,hh.trans (thirds g).2,?_⟩
  · intro he
    have hp : 0 < jump g := lt_of_lt_of_le (by positivity) hd
    unfold jump at hp
    rw [he.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Iic _),
        he.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _),sub_self] at hp
    exact lt_irrefl _ hp
  intro a b ha hb
  exact ⟨hd.trans (secants g a b ha hb), fun _ _ hv hz =>
    hd.trans (sub_le_sub (left_compare hv ha) (right_compare hz hb))⟩

end FrustratedXXZ
