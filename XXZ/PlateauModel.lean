module

public import XXZ.Model

/-!
# Charge sectors as tests on the full Hamiltonian, plateau half-width and thermal pressure
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

/-- Occupation-number support test on a full Fock vector. -/
def NumberSector {X : Type} [Fintype X] (n : ℤ) (ψ : Wave X) : Prop :=
  ∀ σ, ψ σ ≠ 0 → (∑ x, if σ x then (1 : ℤ) else 0) = n

/-- The reference energy is the unrestricted grand-canonical ground energy. -/
def ChargeGap (t K : ℝ) (L : ℕ) (a : ℝ) : Prop :=
  ∀ (n : ℤ) (ψ : Wave (Site L)), NumberSector n ψ → mass ψ = 1 →
    -boxPressure t K (2*K) L * volume L + a * |(n:ℝ) - volume L/2| ≤ energy t K (2*K) L ψ

/-- Half-width of the largest interval centered at the particle–hole field
on which the infinite-volume pressure has slope exactly one half. -/
def width (t K : ℝ) : ℝ :=
  sSup {a : ℝ | 0 ≤ a ∧ ∀ h : ℝ, |h| ≤ a →
    pressure t K (2*K+h) = pressure t K (2*K) + h/2}

/-- Lower end of this interval. -/
def lowerEdge (t K : ℝ) := 2*K - width t K

/-- Logarithmic pressure per lattice site of the complete periodic heat trace. -/
def thermalPressure (t K μ β : ℝ) (L : ℕ) : ℝ :=
  Real.log (NormedSpace.exp ((-(β:ℂ)) • hamiltonian t K μ L)).trace.re / (β * volume L)

end XY.Square
