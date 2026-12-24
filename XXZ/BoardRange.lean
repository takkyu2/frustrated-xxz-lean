module

public import XXZ.BoardPick

/-!
# All negligible-loss observers have a periodic representative with the same signed density
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Axis

open Disk Neel Time CellOrder

variable {X : Type} [Fintype X] {L : ℕ} {U : Op (Site L)}
  {t K a b c s r ε δ : ℝ} {x y : Cell} {A B : Spot}
  {w : Observer} {ω η : State} {V : State → ℝ}

open XY.Square.Dynamic Switch
variable {m : Table (Site L)} {u : Word Cell} {μ : ℝ}


theorem pick_limit (v : Trial Run) (hn : v.L = Prod.snd) :
    ∃ ω, Repeats 1 ω ∧ Tendsto (fun i => view (picked (v.m i))) stages (𝓝 ω) := by
  have he : ∀ᶠ i in (stages : Filter Run), Even (v.L i + 3) := hn.symm ▸ stage_even
  obtain ⟨ω,_,h⟩ := stage_compact bounded_compact (u := fun i => view (picked (v.m i)))
    (he.mono fun i hi => mem_bounded.mpr (fun _ => ensemble_bound (picked_mem hi (v.unit i)) _))
  refine ⟨ω,⟨limit_local h ?_,?_⟩,h⟩
  · intro X _ f
    have hL : Tendsto v.L stages atTop := hn.symm ▸ stage_snd
    filter_upwards [hL.eventually (project_eventually_injective f),he] with i hi hi'
    simp only [view,relabel_comp]
    exact pull_ensemble (picked_mem hi' (v.unit i)) ⟨_,hi⟩
  intro x u
  have hh := tendsto_pi_nhds.mp h
  exact tendsto_nhds_unique_of_eventuallyEq (hh _) (hh u)
    (he.mono fun i hi => picked_period hi (v.m i) x u)

theorem representative (h : Arises (base t K μ) w) :
    ∃ ω, PeriodicMin t K μ 1 ω ∧ Tracks w (cellMean 1 ω) ∧ w board = mag ω := by
  obtain ⟨v,hn,hw,he⟩ := h
  obtain ⟨ω,ho,hh⟩ := pick_limit v hn
  have hL : Tendsto v.L stages atTop := hn.symm ▸ stage_snd
  have hu : ∀ᶠ i in (stages : Filter Run), Even (v.L i + 3) := hn.symm ▸ stage_even
  have hv : Tendsto v.sample stages (𝓝 (cellMean 1 ω)) :=
    ((continuous_mean 1).continuousAt.tendsto.comp hh).congr' (hu.mono fun i hi =>
      (picked_mean hi _).trans (meanRead_eq (v.unit i)).symm)
  refine ⟨ω,⟨ho,mean_ti ho,?_⟩,tracks_of hw hv,?_⟩
  · intro η hη
    have hp := ((continuous_densityEnergy t K μ).continuousAt.tendsto.comp hv).add
      ((box_pressure_limit t K μ).comp hL)
    have hz := tendsto_nhds_unique_of_eventuallyEq he hp
      (Eventually.of_forall fun i => loss_base v i t K μ)
    obtain ⟨ξ,hξ⟩ := ti_exists t K μ
    linarith only [hz,hξ.pressure,hξ.2 η hη]
  apply tendsto_nhds_unique_of_eventuallyEq (hw _ board_local) (mag_cont.continuousAt.tendsto.comp hh)
  filter_upwards [hu] with i hi
  rw [Function.comp_apply,mag,picked_signed hi]
  exact board_read hi (v.unit i)

end Axis

end XY.Square.Pulse
