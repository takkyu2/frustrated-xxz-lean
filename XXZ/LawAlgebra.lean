module

public import XXZ.ClusterTurn

/-!
# Word moments determine the law of a compact family of clustering periodic states
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Neel

open CellOrder Finset Matrix

open MeasureTheory
open Set Algebra Submodule

variable {X : Type} [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X] [CompactSpace X]
  {F : X → State} {L : ℕ} {p q : ProbabilityMeasure X}


structure Family (F : X → State) (L : ℕ) : Prop where
  continuous : Continuous F
  periodic : ∀ x, Repeats L (F x)
  clusters : ∀ x, SpatialCluster (F x)

namespace Family

variable (h : Family F L)

def read (w : Word Cell) : C(X,ℂ) :=
  ⟨fun u => F u w,(continuous_apply _).comp h.continuous⟩

def records : StarSubalgebra ℂ C(X, ℂ) where
  toSubalgebra := Algebra.adjoin ℂ (range h.read)
  star_mem' := by
    change Algebra.adjoin ℂ (range h.read) ≤ star (Algebra.adjoin ℂ (range h.read))
    apply Algebra.adjoin_le
    rintro _ ⟨w,rfl⟩
    exact Algebra.subset_adjoin ⟨adjW w,ContinuousMap.ext fun u => (h.periodic u).1.valid.conj w⟩

omit [MeasurableSpace X] [BorelSpace X] in
theorem distinguishes (hi : Function.Injective F) : h.records.SeparatesPoints := by
  intro x y hxy
  obtain ⟨w,hw⟩ : ∃ w, F x w ≠ F y w :=
    not_forall.mp fun he => hxy (hi (funext he))
  exact ⟨_,⟨h.read w,Algebra.subset_adjoin ⟨w,rfl⟩,rfl⟩,hw⟩

omit [MeasurableSpace X] [BorelSpace X] in
theorem dense (hi : Function.Injective F) :
    (span ℂ (Submonoid.closure (range h.read) : Set C(X,ℂ))).topologicalClosure = ⊤ := by
  rw [← adjoin_eq_span]
  exact congrArg (fun s : StarSubalgebra ℂ C(X,ℂ) => s.toSubalgebra.toSubmodule)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints
      h.records (h.distinguishes hi))

def averageLaw (p : ProbabilityMeasure X) : C(X, ℂ) →L[ℂ] ℂ := by
  let L : C(X, ℂ) →ₗ[ℂ] ℂ := {
    toFun := fun f => ∫ z, f z ∂(p : Measure X)
    map_add' := fun f g => integral_add
      (f.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      (g.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    map_smul' := fun r f => integral_const_mul _ _ }
  apply L.mkContinuous 1
  intro f
  rw [one_mul]
  exact (BoundedContinuousFunction.mkOfCompact f).norm_integral_le_norm (μ := (p : Measure X))


theorem integrals (p : ProbabilityMeasure X) (f : C(X,ℂ)) (u v : Word Cell) :
    Tendsto (fun n : ℕ => averageLaw p (f * h.read (u ++ (stride L).word (n,0) v))) atTop
      (𝓝 (averageLaw p (f * (h.read u * h.read v)))) := by
  let Y := fun (n : ℕ) (d : X) => f d * F d (u ++ (stride L).word (n,0) v)
  let y := fun d : X => f d * (F d u * F d v)
  apply tendsto_integral_of_dominated_convergence (μ := (p : Measure X))
    (F := Y) (f := y) (fun _ => ‖f‖)
  · exact fun z =>
      (f.continuous.mul ((continuous_apply _).comp h.continuous)).aestronglyMeasurable
  · exact integrable_const _
  · refine fun z => Eventually.of_forall fun d => ?_
    unfold Y
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) ((h.periodic d).1.bound _)).trans
      (f.norm_coe_le_norm _)
  refine Eventually.of_forall fun d => Tendsto.const_mul _ ?_
  have hi : Function.Injective (fun z : Cell => (L+3) • z) :=
    smul_right_injective _ (by omega : L+3 ≠ 0)
  have hk : Function.Injective (fun n : ℕ => ((n:ℤ), (0:ℤ))) :=
    fun _ _ he => Int.ofNat_inj.mp (congrArg Prod.fst he)
  have hh := ((h.clusters d u v).comp hi.tendsto_cofinite).comp
    (hk.tendsto_cofinite.mono_left atTop_le_cofinite)
  simp only [Function.comp_def,(h.periodic d).2] at hh
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_zero_iff_norm_tendsto_zero.mp hh)

end Family

end Neel

end XY.Square
