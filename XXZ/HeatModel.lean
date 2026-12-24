module

public import XXZ.PlateauModel

/-!
# Infinite-volume heat pressure and supporting densities
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

/-- First send the unrestricted integer side to infinity at fixed inverse temperature. -/
def heatPressure (t K μ β : ℝ) := limUnder atTop (thermalPressure t K μ β)

/-- Densities of the supporting affine functions at the specified chemical potential. -/
def HeatTangent (t K μ β ρ : ℝ) : Prop :=
  ∀ v : ℝ, heatPressure t K μ β + (v - μ) * ρ ≤ heatPressure t K v β

end XY.Square
