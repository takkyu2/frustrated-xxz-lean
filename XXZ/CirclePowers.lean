module

public import XXZ.MixFace
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Integer moments determine a Borel probability law on the phase circle
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Mixing

open MeasureTheory


open Set Algebra Submodule

def harmonic (n : ℤ) : C(Circle, ℂ) :=
  ⟨fun z => (z:ℂ)^n, (show Continuous (fun z : Circle => (z:ℂ)) from
    continuous_subtype_val).zpow₀ _ (fun z => Or.inl (Circle.coe_ne_zero z))⟩

theorem harmonic_neg (n : ℤ) : harmonic (-n) = star (harmonic n) := by
  ext1 z
  change (z:ℂ)^(-n) = conj ((z:ℂ)^n)
  rw [zpow_neg,← Circle.coe_zpow,← Circle.coe_inv_eq_conj,Circle.coe_inv]

def trig : StarSubalgebra ℂ C(Circle, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (range harmonic)
  star_mem' := by
    change Algebra.adjoin ℂ (range harmonic) ≤ star (Algebra.adjoin ℂ (range harmonic))
    apply Algebra.adjoin_le
    rintro _ ⟨n,rfl⟩
    exact Algebra.subset_adjoin ⟨-n,harmonic_neg n⟩

theorem trig_span : trig.toSubalgebra.toSubmodule = span ℂ (range harmonic) := by
  apply adjoin_eq_span_of_subset
  refine Set.Subset.trans ?_ Submodule.subset_span
  intro f hf
  refine Submonoid.closure_induction (fun _ => id) ⟨0,?_⟩ ?_ hf
  · ext1 z
    exact zpow_zero _
  rintro _ _ _ _ ⟨n,rfl⟩ ⟨m,rfl⟩
  exact ⟨n+m,ContinuousMap.ext fun z => zpow_add₀ (Circle.coe_ne_zero z) _ _⟩

theorem harmonics_dense : (span ℂ (range harmonic)).topologicalClosure = ⊤ := by
  have he : trig.SeparatesPoints := by
    intro x y hxy
    refine ⟨_,⟨harmonic 1,Algebra.subset_adjoin ⟨1,rfl⟩,rfl⟩,?_⟩
    change (x:ℂ)^(1:ℤ) ≠ (y:ℂ)^(1:ℤ)
    simpa using (Circle.coe_injective.ne hxy)
  rw [← trig_span]
  exact congrArg (fun s : StarSubalgebra ℂ C(Circle,ℂ) => s.toSubalgebra.toSubmodule)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints trig he)

def averageLaw (p : ProbabilityMeasure Circle) : C(Circle, ℂ) →L[ℂ] ℂ := by
  let L : C(Circle, ℂ) →ₗ[ℂ] ℂ := {
    toFun := fun f => ∫ z, f z ∂(p : Measure Circle)
    map_add' := fun f g => integral_add
      (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      (g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    map_smul' := fun r f => integral_const_mul _ _ }
  apply L.mkContinuous 1
  intro f
  rw [one_mul]
  exact (BoundedContinuousFunction.mkOfCompact f).norm_integral_le_norm (μ := (p : Measure Circle))

theorem law_ext {p q : ProbabilityMeasure Circle}
    (h : ∀ n : ℤ, averageLaw p (harmonic n) = averageLaw q (harmonic n)) : p = q := by
  have he : span ℂ (range harmonic) ≤ LinearMap.ker (averageLaw p - averageLaw q).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨n,rfl⟩
    exact sub_eq_zero.mpr (h n)
  have ht := Submodule.topologicalClosure_minimal _ he (averageLaw p - averageLaw q).isClosed_ker
  rw [harmonics_dense] at ht
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let g : C(Circle,ℂ) := ⟨fun z => (f z:ℂ),Complex.continuous_ofReal.comp f.continuous⟩
  have ha : averageLaw p g - averageLaw q g = 0 := ht (Submodule.mem_top (x := g))
  change (∫ z, (f z:ℂ) ∂(p : Measure Circle)) - (∫ z, (f z:ℂ) ∂(q : Measure Circle)) = 0 at ha
  rw [integral_complex_ofReal,integral_complex_ofReal,sub_eq_zero,Complex.ofReal_inj] at ha
  exact ha

end Mixing

end XY.Square
