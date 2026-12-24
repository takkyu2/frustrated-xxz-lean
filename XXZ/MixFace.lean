module

public import XXZ.Barycenter

/-!
# Convexity and separation of a compact set of minimizing moment tables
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


omit [T2Space X] in
theorem blend_mem {S : Set State} (hc : Continuous F) (hs : IsCompact S) (hv : Convex ℝ S)
    (hh : ∀ z, F z ∈ S) (p : ProbabilityMeasure X) : blend F p ∈ S := by
  let W (w : Word Cell) := {u : State | u w = blend F p w}
  have hw (w) : IsClosed (W w) := isClosed_eq (continuous_apply w) continuous_const
  suffices ∀ s : Finset (Word Cell), (S ∩ ⋂ i ∈ s, W i).Nonempty by
    obtain ⟨u,hu,he⟩ := hs.inter_iInter_nonempty W hw this
    have h' : u = blend F p := funext fun w => Set.mem_iInter.mp he w
    rwa [← h']
  intro s
  let R : State →ₗ[ℝ] (s → ℂ) :=
    LinearMap.pi (fun i => LinearMap.proj i.val)
  have hr : Continuous R := continuous_pi fun i => continuous_apply i.val
  have hi : Integrable (fun x => R (F x)) (p : Measure X) :=
    (hr.comp hc).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hm := (hv.linear_image R).integral_mem (hs.image hr).isClosed
    (Eventually.of_forall fun z => Set.mem_image_of_mem R (hh z)) hi
  obtain ⟨u,hu,he⟩ := hm
  refine ⟨u,hu,Set.mem_iInter.mpr fun i => Set.mem_iInter.mpr fun h => ?_⟩
  let Q : (s → ℂ) →L[ℝ] ℂ := ContinuousLinearMap.proj (⟨i,h⟩ : s)
  exact (congrArg Q he).trans (Q.integral_comp_comm hi).symm

theorem convex_min (t K μ : ℝ) : Convex ℝ {ω | Minimizes t K μ ω} := by
  intro u hu v hv a b ha hb he
  have h : Minimizes t K μ u := hu
  have k : Minimizes t K μ v := hv
  apply min_iff.mpr
  constructor
  · refine ⟨fun X _ f => ?_,fun x w => ?_⟩
    · exact convex_closedConvexHull (h.1.1 X f) (k.1.1 X f) ha hb he
    simp only [Pi.add_apply,Pi.smul_apply,h.1.2 x w,k.1.2 x w]
  have hh : densityEnergy t K μ (a • u + b • v) =
      a * densityEnergy t K μ u + b * densityEnergy t K μ v := by
    simp only [densityEnergy,rho,corr,pairs,joint,Pi.add_apply,Pi.smul_apply,
      Complex.add_re,Complex.smul_re,smul_eq_mul,Fintype.sum_bool]
    ring
  rw [hh,h.pressure,k.pressure,← add_mul,he,one_mul]

theorem represent (hc : Continuous F) (he : ∀ ω, Extremal t K μ ω → ω ∈ Set.range F)
    (hw : Minimizes t K μ ω) : ω ∈ Set.range (blend F) := by
  by_contra hn
  obtain ⟨f,r,hf,hr⟩ := geometric_hahn_banach_closed_point (convex hc) (compact hc).isClosed hn
  have hm (u v w : State) (h : Mid w u v) : f w = (f u + f v)/2 := by
    rw [← h.eq,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    ring
  obtain ⟨η,hη,hl,hx⟩ := peak (min_compact t K μ) hw f.continuous hm
  obtain ⟨z,rfl⟩ := he η ⟨hη,fun u v hu hv => hx u hu v hv⟩
  exact (hf (F z) (pure F z)).not_ge (hr.le.trans hl)

end Mixing

end XY.Square
