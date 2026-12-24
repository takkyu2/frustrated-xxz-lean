module

public import XXZ.Model
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Borel probability laws of number rotations
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

/-- Global number rotation with annihilation amplitude multiplied by z. -/
def numberRotation (η : State) (z : Circle) : State :=
  fun w => (z : ℂ) ^ (-charge w) * η w

/-- Mixing the full family of local moments by one common Borel probability law. -/
def phaseMixture (η : State) (p : MeasureTheory.ProbabilityMeasure Circle) : State :=
  fun w => ∫ z, numberRotation η z w ∂(p : MeasureTheory.Measure Circle)

end XY.Square
