module

public import XXZ.BoardCoset

/-!
# Realizing every periodic slope at a vanishing loss on the auxiliary scale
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


theorem contrast_input (hl : Even (L+3)) (ω : State) (j : Site 1) :
    contrast (input ω L j) num = block L fun i =>
      color L i • color 1 j • atPos ω num (liftSite 1 j + liftSite L i) := by
  rw [contrast,← block_translate (fun i =>
    color L i • color 1 j • atPos ω num (liftSite 1 j+liftSite L i)) (project L (liftSite 1 j))]
  apply congrArg (block L)
  funext i
  rw [smul_smul,show color L (i+project L (liftSite 1 j))*color 1 j = color L i from
    color_flip hl i (liftSite 1 j)]
  simp [input,pull_apply,atPos,slide,Shifts.word,plane,num,shiftMap,add_comm i]

theorem contrast_prepare (hl : Even (L+3)) (h : Repeats 1 ω) :
    contrast (prepare ω L) num = signedWord ω num := by
  have he : contrast (prepare ω L) num = block 1 (fun j => contrast (input ω L j) num) := by
    simp only [contrast,prepare,block_apply,distribute_block]
    exact exchange L 1 _
  rw [he]
  simp only [contrast_input hl]
  rw [exchange 1 L (fun j i => color L i • color 1 j • atPos ω num (liftSite 1 j+liftSite L i))]
  have hx (i : Site L) : block 1 (fun j =>
      color L i • color 1 j • atPos ω num (liftSite 1 j+liftSite L i)) = signedWord ω num := by
    rw [← distribute_block,signed_shift h,smul_smul]
    rw [show color L i * stagger (liftSite L i) = 1 from color_unit _,one_smul]
  simp only [hx,block_const]

theorem prepared (h : PeriodicMin t K μ 1 ω) :
    ∃ w, Rapid (base t K μ) w ∧ Tracks w (cellMean 1 ω) ∧ w board = mag ω := by
  let u : Trial Run := ⟨Prod.snd,fun i => prepare ω i.2,fun i => prepare_mem h.1.1 i.2⟩
  obtain ⟨w,hw⟩ := observe u stages
  have hs (i : Run) : u.sample i = approx (cellMean 1 ω) i.2 := by
    rw [Trial.sample,meanRead_eq (u.unit i)]
    change view (central (prepare ω i.2)) = _
    rw [center_prepare]
    rfl
  refine ⟨w,⟨u,rfl,hw,?_⟩,tracks_of hw (((approx_limit h.2.1).comp stage_snd).congr
    fun i => (hs i).symm),?_⟩
  · have hp : Tendsto (fun i : Run => excess t K μ (cellMean 1 ω) i.2 / i.1^2) nested (𝓝 0) := by
      rw [tendsto_iff_forall_eventually_mem]
      intro U hU
      rw [nested,eventually_curry_iff]
      refine Eventually.of_forall fun s => ?_
      have hh : Tendsto (fun L => excess t K μ (cellMean 1 ω) L / s^2) atTop (𝓝 0) := by
        simpa using (excess_zero h.2).div_const (s^2)
      exact hh.eventually (eventually_mem_set.mpr hU)
    apply (hp.mono_left stages_le).congr
    intro i
    rw [loss_base,hs]
    rfl
  apply tendsto_nhds_unique_of_eventuallyEq (hw _ board_local) tendsto_const_nhds
  filter_upwards [stage_even] with i hi
  exact (board_read hi (prepare_mem h.1.1 _)).trans (congrArg Complex.re (contrast_prepare hi h.1))

end Axis

end XY.Square.Pulse
