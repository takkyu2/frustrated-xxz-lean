module

public import XXZ.PhaseModel
public import XXZ.States
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Barycentres of compact families in the topology of local moments
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Mixing

open MeasureTheory

variable {X : Type} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
  [T2Space X] [CompactSpace X] {F : X → State} {p q : ProbabilityMeasure X}
  {t K μ : ℝ} {ω η ξ : State}


def blend (F : X → State) (p : ProbabilityMeasure X) : State :=
  fun w => ∫ x, F x w ∂(p : Measure X)

omit [T2Space X] in
theorem continuous_blend (hc : Continuous F) : Continuous (blend F) := by
  apply continuous_pi
  intro w
  refine continuous_iff_continuousAt.mpr fun p => ?_
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto
    (μ := p) ℂ).mp (show Tendsto (fun q => q) (𝓝 p) (𝓝 p) from tendsto_id)
  exact h (BoundedContinuousFunction.mkOfCompact ⟨fun x => F x w,(continuous_apply w).comp hc⟩)

theorem compact (hc : Continuous F) : IsCompact (Set.range (blend F)) :=
  isCompact_range (continuous_blend hc)

omit [T2Space X] in
theorem convex (hc : Continuous F) : Convex ℝ (Set.range (blend F)) := by
  rintro _ ⟨p,rfl⟩ _ ⟨q,rfl⟩ a b ha hb he
  let ν := ENNReal.ofReal a • (p : Measure X) + ENNReal.ofReal b • (q : Measure X)
  have hν : IsProbabilityMeasure ν := by
    constructor
    simp [ν,← ENNReal.ofReal_add ha hb,he]
  refine ⟨⟨ν,hν⟩,?_⟩
  funext w
  have hh : Continuous (fun x => F x w) := (continuous_apply w).comp hc
  have hs := hh.integrable_of_hasCompactSupport (μ := (p : Measure X)) (.of_compactSpace _)
  have ht := hh.integrable_of_hasCompactSupport (μ := (q : Measure X)) (.of_compactSpace _)
  change (∫ x, F x w ∂ν) = _
  rw [integral_add_measure (hs.smul_measure ENNReal.ofReal_ne_top)
    (ht.smul_measure ENNReal.ofReal_ne_top),integral_smul_measure,integral_smul_measure,
    ENNReal.toReal_ofReal ha,ENNReal.toReal_ofReal hb]
  rfl

omit [CompactSpace X] in
theorem pure (F : X → State) (x : X) : F x ∈ Set.range (blend F) := by
  refine ⟨⟨Measure.dirac x,inferInstance⟩,funext fun w => ?_⟩
  exact integral_dirac (fun y => F y w) x

end Mixing

end XY.Square
