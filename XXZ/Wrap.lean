module

public import XXZ.Marginal
public import XY.Paths

/-!
# Periodizing arbitrary one-cell invariant states on all tori
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Switch

variable {L : ℕ} {ω : State} {t K μ : ℝ}
  {X : Type} [Fintype X] {m : Table (Site L)}

def sampleBox (ω : State) (L : ℕ) : Table (Site L) :=
  block L fun z => pull (Equiv.addLeft z).toEmbedding (pull (liftSite L) ω)

def Uniform (m : Table (Site L)) : Prop := ∀ z : Site L, pull (Equiv.addLeft z).toEmbedding m = m

theorem sampleBox_mem (h : Local ω) (L) : sampleBox ω L ∈ ensembles (Site L) :=
  block_mem convex_closedConvexHull L _ fun _ => pull_ensemble (h _ _) _

theorem uniform (ω : State) (L : ℕ) : Uniform (sampleBox ω L) := by
  intro z
  funext w
  rw [pull_apply,sampleBox,block_apply,block_apply]
  refine Fintype.sum_equiv (Equiv.addRight z) _ _ (fun i => ?_)
  simp only [Equiv.coe_addRight,pull_apply,relabel_comp]
  congr 3
  funext x
  exact congrArg (liftSite L) (add_assoc i z x).symm

def approx (ω : State) (L : ℕ) : State := fun w => sampleBox ω L (relabel (project L) w)

theorem seam_error (h : TI ω) (f : X ↪ Cell)
    (hi : Function.Injective (project L ∘ f)) (w : Word X) :
    ‖approx ω L (relabel f w) - ω (relabel f w)‖ ≤ ∑ i, block L (seamCost L (f i)) := by
  have hbox : approx ω L (relabel f w) =
      block L (fun z => ω (relabel (frameAt L f hi z) w)) := by
    simp only [approx,sampleBox,block_apply,pull_apply,relabel_comp]
    rfl
  rw [hbox,block_sum (fun z i => seamCost L (f i) z)]
  have eq : ∀ (g : Site L → ℂ) (a : ℂ), block L g - a = block L (fun z => g z - a) := by
    intro g a
    conv => lhs; rhs; rw [← block_const L a]
    simp only [block,smul_sub,Finset.sum_sub_distrib]
  rw [eq]
  refine (norm_block L _).trans (block_le L ?_)
  intro z
  by_cases he : ∀ i, liftSite L (z + project L (f i)) = liftSite L z + f i
  · have hf : ⇑(frameAt L f hi z) = (liftSite L z + ·) ∘ f := funext he
    rw [hf,← relabel_comp,h.2,sub_self,norm_zero]
    exact Finset.sum_nonneg fun i _ => seamCost_nonneg _ _ _
  push Not at he
  obtain ⟨i,hi'⟩ := he
  refine (norm_sub_le _ _).trans ((add_le_add (h.1.bound _) (h.1.bound _)).trans ?_)
  refine le_trans ?_ (Finset.single_le_sum (f := fun j => seamCost L (f j) z)
    (fun j _ => seamCost_nonneg _ _ _) (Finset.mem_univ i))
  norm_num [seamCost,hi']

theorem approx_limit (h : TI ω) : Tendsto (approx ω) atTop (𝓝 ω) := by
  apply tendsto_pi_nhds.mpr
  intro w
  obtain ⟨v,hv⟩ := local_word (F := sites w) (w := w) (Finset.Subset.refl _)
  let f := inPatch (sites w)
  have hz : Tendsto (fun L => ∑ i, block L (seamCost L (f i))) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ (fun i _ => seamCost_limit (f i))
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ => norm_nonneg _)
    ((project_eventually_injective f).mono fun _ hi => by
      have he := seam_error h f hi v
      rw [show relabel f v = w from hv] at he
      exact he) hz)

theorem Uniform.shift (h : Uniform m) (x : Site L) (w : Word (Site L)) :
    m (relabel (x + ·) w) = m w := congrFun (h x) w

theorem Uniform.pair (h : Uniform m) (x y : Site L) :
    XY.pair m x (x + y) = XY.pair m 0 y := by
  simpa [XY.pair] using congrArg Complex.re (h.shift x [(0,true),(y,false)])

theorem Uniform.joint (h : Uniform m) (x y : Site L) :
    Square.joint m x (x + y) = Square.joint m 0 y := by
  simpa [Square.joint] using congrArg Complex.re (h.shift x [(0,true),(0,false),(y,true),(y,false)])

theorem sample_total (t K μ : ℝ) (ω : State) (L) :
    total t K μ L (sampleBox ω L) = volume L * densityEnergy t K μ (approx ω L) := by
  have h := uniform ω L
  have he (x) : pair (sampleBox ω L) x x = pair (sampleBox ω L) 0 0 := by simpa using h.pair x 0
  simp only [total,XY.total,countPairs,h.pair,h.joint,he,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  simp only [densityEnergy,pairs,rho,corr,approx,pair,joint,volume,
    relabel_cons,relabel_nil,project_zero]
  ring

def excess (t K μ : ℝ) (ω : State) (L : ℕ) :=
  densityEnergy t K μ (approx ω L) + boxPressure t K μ L

theorem excess_zero (h : Minimizes t K μ ω) : Tendsto (excess t K μ ω) atTop (𝓝 0) := by
  have he := (continuous_densityEnergy t K μ).continuousAt.tendsto.comp (approx_limit h.1)
  unfold excess
  simpa [h.pressure] using he.add (box_pressure_limit t K μ)

theorem allowance (t K μ : ℝ) (ω : State) (hm : m ∈ ensembles (Site L)) :
    total t K μ L (sampleBox ω L) - total t K μ L m ≤ volume L * excess t K μ ω L := by
  obtain ⟨ψ,hψ⟩ := exists_ground t K μ L
  rw [sample_total,excess,hψ.pressure,mul_add,mul_div_cancel₀ _ (volume_pos L).ne']
  linarith [hψ.le_total hm]

end Switch

end XY.Square
