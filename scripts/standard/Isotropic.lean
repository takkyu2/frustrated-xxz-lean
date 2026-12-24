module

public import J1J2.Stability
public import XXZ.AtlasEnergy
public import XXZ.Atlas.Credit

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix

/-- Normalize the single-layer isotropic estimate to physical spins σ/2;
the finite singlet test, its integral, and its trial state are imported as verified proofs. -/
theorem radius_floor : 81/10000 ≤ radiusSq := by
  have h := Dots.Atlas.Invoice.neel Dots.Atlas.Singlet.credit
    (t := 1/2) (by norm_num)
  rw [show 4*(1/2:ℝ) = 2*(2*(1/2)) by norm_num] at h
  unfold radiusSq Neel.radius
  linarith only [h]

theorem positive_gap :
    ∃ c δ : ℝ, 0 < c ∧ c ≤ 1/4 ∧ 0 < δ ∧ ∀ g, 0 ≤ g → g ≤ c → δ ≤ jump g :=
  jump_of_reference (lt_of_lt_of_le (by norm_num) radius_floor)

/-- A local anisotropy transition holds around η = 1 with uniform constants chosen before the anisotropy, coupling, and minimizer. -/
theorem transition :
    ∃ c ε δ : ℝ, 0 < c ∧ c ≤ 1/4 ∧ 0 < ε ∧ ε ≤ 1/2 ∧ 0 < δ ∧
      ∀ g, 0 ≤ g → g ≤ c → δ ≤ jump g ∧
      ∀ η, |η-1| ≤ ε → ∀ ω, Ground (1/2) η g ω →
        (η < 1 → 1/200 ≤ bX ω + bY ω) ∧
        (η = 1 → 1/125 ≤ bX ω + bY ω + bZ ω) ∧ (1 < η → 1/400 ≤ bZ ω) :=
  neighborhood_of_reference radius_floor

end FrustratedXXZ
