module

public import XXZ.Model

/-!
# The variational hard-square problem at infinite nearest-neighbour repulsion
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

/-- Every nearest-neighbour occupancy projector has expectation zero.
The local density matrices are supported on independent configurations. -/
def HardSquare (ω : State) : Prop :=
  TI ω ∧ ∀ (x : Cell) (a : Bool), joint ω x (x + step a) = 0

/-- Number of missing particles per site relative to a filled sublattice. -/
def defect (ω : State) := 1/2 - rho ω

/-- Hopping expectation per site, both directions of each undirected edge.
On hard squares this is also the expectation of the compressed hopping. -/
def kinetic (ω : State) := 2 * ∑ a, (corr ω 0 (step a)).re

/-- Variational kinetic gain per missing particle. -/
def Csquare : ℝ :=
  sSup {r | ∃ ω, HardSquare ω ∧ 0 < defect ω ∧ r = kinetic ω / defect ω}

/-- Fixed-field limiting pressure. Independent configurations are used only in this comparison. -/
def hardPressure (t μ : ℝ) : ℝ :=
  sSup {p | ∃ ω, HardSquare ω ∧ p = t * kinetic ω + μ * rho ω}

end XY.Square
