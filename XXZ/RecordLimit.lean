module

public import XXZ.ScalarWord

/-!
# Identification of the full limiting state of the readout mixtures
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Selection

open Switch XY.Square.Dynamic Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

open Pulse Expansion
variable {L : ℕ} {t K μ D : ℝ} {b : Bool} {ω η ξ : State}
  {m : (L : ℕ) → Table (Site L)} {f : ℕ → ℕ}

theorem image_bounded {m : Table (Site L)} (hm : m ∈ ensembles (Site L)) : image m ∈ bounded := by
  rw [mem_bounded]
  exact fun _ => ensemble_bound (central_mem hm) _

theorem image_ti (hm : ∀ L, m L ∈ ensembles (Site L)) (hf : Tendsto f atTop atTop)
    (h : Tendsto (fun i => image (m (f i))) atTop (𝓝 ω)) : TI ω := by
  refine ⟨limit_local h ?_,limit_invariant h (Eventually.of_forall fun i => ?_)⟩
  · intro X _ e
    filter_upwards [hf.eventually (project_eventually_injective e)] with i hi
    simp only [image,view,relabel_comp]
    exact pull_ensemble (central_mem (hm _)) ⟨_,hi⟩
  intro x u
  rw [image,view,relabel_comp]
  have hh := (central_uniform (m (f i))).shift (project (f i) x) (relabel (project (f i)) u)
  rw [relabel_comp] at hh
  simpa only [view,Function.comp_def,project_add] using hh

theorem Record.bound (h : Record t K μ η b D L (m L)) (hw : TI η) :
    densityEnergy t K μ (image (m L)) ≤ densityEnergy t K μ η + (8*|t|+4*|K|)/(L+3:ℝ) := by
  rw [image_energy _ _ _ h.mem,h.energy,div_le_iff₀ (volume_pos L)]
  refine (seam_total t K μ L hw).trans ?_
  rw [volume_eq]
  have hl : (0:ℝ) < L+3 := by positivity
  exact le_of_eq (by field_simp)

theorem record_limit (ht : 0 < t) (hw : AlignedState t K μ η)
    (hp : 0 < (amplitude η).re) (hr : ∀ L, Record t K μ η b D L (m L)) :
    Tendsto (fun L => image (m L)) atTop (𝓝 η) := by
  apply tendsto_of_subseq_tendsto
  intro f hf
  obtain ⟨ω,_,u,hu,hω⟩ := bounded_compact.tendsto_subseq
    (x := fun i => image (m (f i))) (fun i => image_bounded (hr _).mem)
  let g := f ∘ u
  have hg := hf.comp hu.tendsto_atTop
  have he := (continuous_densityEnergy t K μ).continuousAt.tendsto.comp hω
  have hv := (boundary_zero t K).comp hg
  have hx := le_of_tendsto_of_tendsto he (tendsto_const_nhds.add hv)
    (Eventually.of_forall fun i => (hr (g i)).bound hw.minimum.1)
  have hm : Minimizes t K μ ω := ⟨image_ti (m := m) (fun _ => (hr _).mem) hg hω,
    fun ξ hξ => (by simpa using hx : densityEnergy t K μ ω ≤ densityEnergy t K μ η).trans
      (hw.minimum.2 _ hξ)⟩
  have hn : Agrees η ω := by
    apply same_cyl ht hw.minimum hm
    intro w
    exact tendsto_nhds_unique_of_eventuallyEq
      (re_limit (tendsto_pi_nhds.mp ((approx_limit hw.minimum.1).comp hg) (cyl w)))
      (re_limit (tendsto_pi_nhds.mp hω (cyl w)))
      (Eventually.of_forall fun i => ((hr (g i)).cylinders w).symm)
  have hs : transverse η = transverse ω := tendsto_nhds_unique_of_eventuallyEq
    tendsto_const_nhds (continuous_transverse.continuousAt.tendsto.comp hω)
    (Eventually.of_forall fun i => (hr (g i)).spin.symm)
  rw [transverse_eq hw.minimum.1.1,transverse_eq hm.1.1] at hs
  have ha := same_lower hw.minimum hm hn hw.condensed (by linarith) hp.ne'
  exact ⟨u,ha.symm ▸ hω⟩

end XY.Square.Selection
