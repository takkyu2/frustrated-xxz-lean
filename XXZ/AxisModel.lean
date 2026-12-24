module

public import XXZ.StaggerModel

/-!
# Signed density of a state with a four by four period
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

/-- The zero-average checkerboard character on the four by four cell. -/
def axisMoment (ω : State) : ℝ :=
  (∑ x ∈ square 1, stagger x * (corr ω x x).re) / volume 1

end XY.Square
