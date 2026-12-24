module

public import XXZ.Model

/-!
# A real transverse source, with a full-space gap stated as a quadratic form
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

/-- The auxiliary field is uniform and acts on the full Fock space. -/
def sourceH (t K μ h : ℝ) (L : ℕ) :=
  hamiltonian t K μ L -
    (h:ℂ) • (∑ x : Site L, (ladder x false + (ladder x false)ᴴ))

/-- A simple lowest level and separation from every orthogonal direction if g is positive. -/
def SourceGap (t K μ h g : ℝ) (L : ℕ) : Prop :=
  ∃ (E : ℝ) (ψ : Wave (Site L)), mass ψ = 1 ∧
    sourceH t K μ h L *ᵥ ψ = (E:ℂ) • ψ ∧
    ∀ v, g * (mass v - ‖∑ σ, conj (ψ σ) * v σ‖^2) ≤
      (ev v (sourceH t K μ h L)).re - E * mass v

end XY.Square
