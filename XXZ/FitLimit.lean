module

public import XXZ.FitStep

/-!
# Diagonal control in the limit and exact neutral recovery
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Selection

open Switch XY.Square.Dynamic Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {X : Type} [Fintype X] {L : ℕ} {m n : Table (Site L)} {ω η : State}
  {t K μ h E δ : ℝ} {S : Finset (Word Cell)} {ψ : Wave (Site L)}

def Agrees (ω η : State) := ∀ w, charge w = 0 → ω w = η w

theorem same_cyl (ht : 0 < t) (hw : Minimizes t K μ ω) (he : Minimizes t K μ η)
    (h : ∀ w, (ω (cyl w)).re = (η (cyl w)).re) : Agrees ω η := by
  apply neutral_eq ht hw he
  intro L
  have hl : Switch.boxLaw ω L = Switch.boxLaw η L := by
    funext σ
    simp only [Switch.boxLaw,Diag.prob,Diag.entry,sampleBox,block_apply,pull_apply,relabel_comp]
    congr 2
    funext z
    let f := (Equiv.addLeft z).toEmbedding.trans (liftSite L)
    have hw' := on_real (cyl_norm ht hw (relabel f (flags σ)))
    have he' := on_real (cyl_norm ht he (relabel f (flags σ)))
    rw [h] at hw'
    exact (show ω (relabel f (matrixWord σ σ)) = η (relabel f (matrixWord σ σ)) by
      simpa only [flags_cyl] using hw'.trans he'.symm)
  unfold light
  rw [hl]

structure Series (t K μ : ℝ) (η : State) where
  p : ℕ → Box t K μ
  grows : Tendsto (fun i => (p i).L) atTop atTop
  small : Tendsto (fun i => (p i).ε) atTop (𝓝 0)
  tends : Tendsto (fun i => (p i).state) atTop (𝓝 η)

theorem Series.ti (a : Series t K μ η) : TI η := by
  apply averaged_limit (ψ := fun i => (a.p i).v) a.grows (fun i => (a.p i).unit)
  exact a.tends.congr fun i => (average_eq_of_invariant _ _ (a.p i).uniform).symm

theorem recover (ht : 0 < t) (hw : Minimizes t K μ ω) (a : Series t K μ η)
    {s : ℕ → Finset (Word Cell)} (hs : ∀ w, ∀ᶠ i in atTop, w ∈ s i)
    (hn : ∀ i, Near (a.p i) ω (s i)) :
    Minimizes t K μ η ∧ Agrees ω η ∧ (amplitude ω).re ≤ (amplitude η).re := by
  have hz := a.small.const_mul 5
  rw [mul_zero] at hz
  have he := (continuous_densityEnergy t K μ).continuousAt.tendsto.comp a.tends
  have hl := he.add ((box_pressure_limit t K μ).comp a.grows)
  have hx := le_of_tendsto_of_tendsto hl hz (Eventually.of_forall fun i => (hn i).2.1)
  have hv : Minimizes t K μ η := by
    refine ⟨a.ti,fun ξ hξ => ?_⟩
    linarith only [hw.pressure,hw.2 ξ hξ,hx]
  refine ⟨hv,same_cyl ht hw hv ?_,?_⟩
  · intro w
    have hr := ((re_limit (tendsto_pi_nhds.mp a.tends (cyl w))).sub_const (ω (cyl w)).re).pow 2
    have hg := le_of_tendsto_of_tendsto hr hz ((hs w).mono fun i hi =>
      (single_le_sum (f := fun u => (((a.p i).state (cyl u)).re - (ω (cyl u)).re)^2)
        (fun u _ => sq_nonneg _) hi).trans (hn i).2.2)
    nlinarith
  have hr := (re_limit (tendsto_pi_nhds.mp a.tends [(0,false)])).add a.small
  rw [add_zero] at hr
  exact ge_of_tendsto hr (Eventually.of_forall fun i => (hn i).1)

theorem select_series (ht : 0 < t) (hw : Minimizes t K μ ω) :
    ∃ η, Nonempty (Series t K μ η) ∧ Minimizes t K μ η ∧ Agrees ω η ∧
      (amplitude ω).re ≤ (amplitude η).re := by
  obtain ⟨f,hf⟩ := exists_surjective_nat (Word Cell)
  let s (n : ℕ) := (range (n+1)).image f
  have hs (w) : ∀ᶠ n in atTop, w ∈ s n := by
    obtain ⟨j,rfl⟩ := hf w
    filter_upwards [eventually_ge_atTop j] with n hn
    exact mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩
  choose p hp he hn using fun n => approximate ht hw (s n)
    (by positivity : (0:ℝ) < 1/((n:ℝ)+1)) (by rw [div_le_iff₀ (by positivity)]; simp) n
  obtain ⟨η,_,g,hg,hη⟩ := bounded_compact.tendsto_subseq (x := fun i => (p i).state)
    (fun _ => Box.bounded _)
  have hL := (tendsto_atTop_mono hp tendsto_id).comp hg.tendsto_atTop
  have hr : Tendsto (fun i => (p i).ε) atTop (𝓝 0) := by
    simp only [he]
    exact tendsto_one_div_add_atTop_nhds_zero_nat
  let a : Series t K μ η := ⟨p ∘ g,hL,hr.comp hg.tendsto_atTop,hη⟩
  exact ⟨η,⟨a⟩,recover ht hw a (s := s ∘ g) (fun w => hg.tendsto_atTop.eventually (hs w))
    (fun i => hn (g i))⟩

end XY.Square.Selection
