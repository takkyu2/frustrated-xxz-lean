module

public import XXZ.PlaneModel

/-!
# Imaginary time in the auxiliary source model
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

/-- Ground vector on all particle numbers. The number sectors are coupled when h is positive. -/
def InField (t K μ h E : ℝ) (L : ℕ) (ψ : Wave (Site L)) :=
  mass ψ = 1 ∧ sourceH t K μ h L *ᵥ ψ = (E:ℂ) • ψ ∧
  ∀ v, E * mass v ≤ (ev v (sourceH t K μ h L)).re

/-- The transverse Pauli matrix perpendicular to the real source. -/
def W {X : Type} (i : X) := Complex.I • (ladder i false - ladder i true)

/-- A two-point function with the ground energy subtracted before exponentiation. -/
def delay (t K μ h E : ℝ) (L : ℕ) (ψ : Wave (Site L)) (x y : Site L) (s : ℝ) : ℂ :=
  let H := sourceH t K μ h L - (E:ℂ) • (1:Op (Site L))
  ev ψ (W x * NormedSpace.exp ((-(s:ℂ)) • H) * W y)

end XY.Square
