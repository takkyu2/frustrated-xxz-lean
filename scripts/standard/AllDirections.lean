module

public import J1J2.Directions
public import XXZ.Surf.Chain

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix


open XY.Square.Dots.Prism

/-- Homogeneity extends the uniform transition and order bounds to unbounded easy-axis anisotropy η > 1. -/
theorem uniform_transition :
    ∃ c δ : ℝ, 0 < c ∧ c ≤ 1/4 ∧ 0 < δ ∧ ∀ g, 0 ≤ g → g ≤ c →
      δ ≤ jump g ∧ ∀ η, 0 ≤ η → ∀ ω, Ground (1/2) η g ω →
        (η < 1 → 1/2000 ≤ bX ω + bY ω) ∧
        (η = 1 → 1/2000 ≤ bX ω + bY ω + bZ ω) ∧ (1 < η → 1/4000 ≤ bZ ω) :=
  from_intervals Ink.Outer.plane Ink.up

end FrustratedXXZ
