module

public import XXZ.SlopePick

/-!
# Uniform control of a moving perturbation and an auxiliary correction
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {G A B : BulkOp} {w : Observer} {v : Trial Run}

variable {F H : Run → BulkOp} {a b δ : ℝ}

theorem Follows.const (h : LocalSum A) : Follows (fun _ => A) A :=
  fun _ _ hv => hv _ h

theorem Follows.add (h : Follows F A) (k : Follows H B) :
    Follows (fun i => F i + H i) (A+B) := by
  intro v w hw
  rw [map_add]
  exact ((h v w hw).add (k v w hw)).congr' (Eventually.of_forall fun i => (read_add _ _ _ _).symm)

theorem Follows.scale (h : Follows F A) {c : Run → ℝ} (ht : Tendsto c stages (𝓝 a)) :
    Follows (fun i => c i • F i) (a • A) := by
  intro v w hw
  rw [map_smul,smul_eq_mul]
  exact (ht.mul (h v w hw)).congr' (Eventually.of_forall fun _ => (read_scale _ _ _ _).symm)

theorem Follows.sum {ι : Type} {Y : ι → Run → BulkOp} {Z : ι → BulkOp}
    (s : Finset ι) (h : ∀ j ∈ s, Follows (Y j) (Z j)) :
    Follows (fun i => ∑ j ∈ s, Y j i) (∑ j ∈ s, Z j) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact Follows.const LocalSum.zero
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h _ (mem_insert_self _ _)).add (ih fun _ hj => h _ (mem_insert_of_mem hj))

theorem guard_pick (h : Follows F A) (k : Follows H B) (G : BulkOp)
    (hl : ∃ w, Rapid G w ∧ a < w A)
    (hc : ∀ w, Arises G w → w B < δ) (hd : 0 < δ) :
    ∀ᶠ i in (stages : Filter Run), slope G (F i + H i) i ≤ slope G (F i) i + δ := by
  by_contra! hbad
  obtain ⟨v,hv,hx⟩ := select_trial G (fun i => F i + H i)
  obtain ⟨w,hw⟩ := observe v stages
  have he : ∀ᶠ i in (stages : Filter Run),
      δ ≤ v.read (H i) i ∧ v.loss G i ≤ (v.read (F i + H i) i - a)*i.1^2 := by
    filter_upwards [stage_pos,hbad,lower_pick h G tendsto_const_nhds hl] with i hi hle hl'
    have hk := hx i hi
    refine ⟨?_,(div_le_iff₀ (pow_pos hi 2)).mp (by linarith)⟩
    rw [read_add] at hk
    linarith [trial_le hv hi G (F i)]
  have hw' : Arises G w := by
    have hu := (((h.add k) v w hw).sub_const a).mul stage_zero
    rw [mul_zero] at hu
    exact ⟨v,hv,hw,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (Eventually.of_forall fun i => v.loss_nonneg G i) (he.mono fun _ hi => hi.2)⟩
  exact (hc w hw').not_ge (ge_of_tendsto (k v w hw) (he.mono fun _ hi => hi.1))

theorem stage_uniform {ι : Type} [TopologicalSpace ι] [Nonempty ι]
    {S : Set ι} {P : Run → ι → Prop} (hs : IsCompact S)
    (h : ∀ u : Run → ι, ∀ x ∈ S, Tendsto u stages (𝓝 x) →
      ∀ᶠ i in (stages : Filter Run), P i (u i)) :
    ∀ᶠ i in (stages : Filter Run), ∀ x ∈ S, P i x := by
  by_contra! hh
  obtain ⟨u,hu⟩ := stage_choose hh.frequently
  obtain ⟨x,hx,ht⟩ := stage_compact hs (hu.mono fun _ hi => hi.1)
  obtain ⟨i,hi,hk⟩ := (hu.and (h u x hx ht)).exists
  exact hi.2 hk

end XY.Square.Pulse
