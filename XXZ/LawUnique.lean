module

public import XXZ.LawAlgebra

/-!
# Recovering all moments of the law by sending one word to infinity at a time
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


namespace Family

variable (h : Family F L)

def EqualAfter (p q : ProbabilityMeasure X) (f : C(X,ℂ)) :=
  ∀ w, averageLaw p (f * h.read w) = averageLaw q (f * h.read w)

theorem multiply {f : C(X,ℂ)} (hf : h.EqualAfter p q f) (u : Word Cell) :
    h.EqualAfter p q (f * h.read u) := by
  intro v
  rw [mul_assoc]
  exact tendsto_nhds_unique ((h.integrals p f u v).congr (fun _ => hf _)) (h.integrals q f u v)

theorem extend {g : C(X,ℂ)} (hg : g ∈ Submonoid.closure (range h.read)) :
    ∀ f, h.EqualAfter p q f → h.EqualAfter p q (f * g) := by
  induction hg using Submonoid.closure_induction with
  | mem x hx =>
    obtain ⟨u,rfl⟩ := hx
    exact fun _ hf => h.multiply hf u
  | one => exact fun _ hf => by rwa [mul_one]
  | mul x y _ _ hx hy =>
    intro f hf
    rw [← mul_assoc]
    exact hy _ (hx _ hf)

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
theorem unit : h.read [] = 1 :=
  ContinuousMap.ext fun x => (h.periodic x).1.valid.unit

include h in
theorem injective [T2Space X] [HasOuterApproxClosed X] (hi : Function.Injective F) :
    Function.Injective (Mixing.blend F) := by
  intro p q hpq
  have h1 : h.EqualAfter p q 1 := by
    intro w
    rw [one_mul]
    exact congrFun hpq w
  have he : span ℂ (Submonoid.closure (range h.read) : Set C(X,ℂ)) ≤
      LinearMap.ker (averageLaw p - averageLaw q).toLinearMap := by
    apply Submodule.span_le.mpr
    intro g hg
    have hh := (h.extend hg _ h1) []
    rw [one_mul,h.unit,mul_one] at hh
    exact sub_eq_zero.mpr hh
  have ht := Submodule.topologicalClosure_minimal _ he (averageLaw p - averageLaw q).isClosed_ker
  rw [h.dense hi] at ht
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let g : C(X,ℂ) := ⟨fun z => (f z:ℂ),Complex.continuous_ofReal.comp f.continuous⟩
  have ha : averageLaw p g - averageLaw q g = 0 := ht (Submodule.mem_top (x := g))
  change (∫ z, (f z:ℂ) ∂(p : Measure X)) - (∫ z, (f z:ℂ) ∂(q : Measure X)) = 0 at ha
  rw [integral_complex_ofReal,integral_complex_ofReal,sub_eq_zero,Complex.ofReal_inj] at ha
  exact ha


end Family

end Neel

end XY.Square
