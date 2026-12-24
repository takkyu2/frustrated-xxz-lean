module

public import J1J2.SlantBudget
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
theorem Slant.explicit_jump (h : 81/10000 ≤ radiusSq) :
    (1/2:ℝ)^3830 ≤ jump 0 ∧
    ∃ c : ℝ, 0 < c ∧ c ≤ 1/4 ∧ ∀ g, 0 ≤ g → g ≤ c →
      (1/2:ℝ)^3831 ≤ jump g ∧ ¬ DifferentiableAt ℝ (energyDensity g) 1 ∧
      (1/2:ℝ)^3831 / 3 ≤ leftRate g - energyDensity g 1 / 3 ∧
      (1/2:ℝ)^3831 / 3 ≤ energyDensity g 1 / 3 - rightRate g ∧
      ∀ a b, a < 1 → 1 < b →
        (1/2:ℝ)^3831 ≤ _root_.slope (energyDensity g) a 1 - _root_.slope (energyDensity g) 1 b ∧
        ∀ u v, Ground (1/2) a g u → Ground (1/2) b g v →
          (1/2:ℝ)^3831 ≤ zRate g u - zRate g v := by
  obtain ⟨c,hc,hu,hw⟩ := Slant.uniform h
  refine ⟨Slant.reference h,c,hc,hu,fun g hg hl => ?_⟩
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

/-- Whenever the torus side length times the anisotropy step meets the explicit threshold,
finite secant differences resolve at least half of the guaranteed derivative jump. -/
theorem Slant.scale {L : ℕ} {g d : ℝ} (hg : 0 ≤ g) (hu : g ≤ 1/4)
    (hd : 0 < d) (hs : 96 ≤ (1/2:ℝ)^3831 * (((L:ℝ)+3)*d))
    (hj : (1/2:ℝ)^3831 ≤ jump g) :
    (1/2:ℝ)^3832 ≤ jump g - 8*(4+8*|g|)/(((L:ℝ)+3)*d) := by
  rw [abs_of_nonneg hg,show 3832 = 3831+1 by rfl,pow_succ,le_sub_comm]
  have hpos : 0 < ((L:ℝ)+3)*d := by positivity
  rw [div_le_iff₀ hpos]
  have he := mul_le_mul_of_nonneg_right hj hpos.le
  generalize (1/2:ℝ)^3831 = E at *
  linarith only [hu,he,hs]

end FrustratedXXZ
