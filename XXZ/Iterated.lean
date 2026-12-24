module

public import XXZ.MomentClass

/-!
# Taking the volume first at every fixed positive auxiliary amplitude
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator


abbrev Run := ℝ × ℕ

abbrev nested : Filter Run := (𝓝[>] (0:ℝ)).curry atTop

instance nested_ne : nested.NeBot := by
  rw [neBot_iff]
  intro h
  have hh : ∀ᶠ _i in nested, False := by rw [h]; simp
  rw [nested,eventually_curry_iff] at hh
  exact hh.exists.choose_spec.exists.choose_spec

/- Only the auxiliary drives use this cofinal family. The volume limits
for pressure, states and the optical kernel still run over every side. -/
def evenNested : Filter Run := nested.map fun i => (i.1,2*i.2+1)

instance evenNested_ne : evenNested.NeBot := by unfold evenNested; infer_instance

def stages : Ultrafilter Run := Ultrafilter.of evenNested

theorem stages_le : (stages : Filter Run) ≤ (𝓝[>] (0:ℝ)).curry atTop := by
  apply (Ultrafilter.of_le evenNested).trans
  intro S hS
  change ∀ᶠ i in (𝓝[>] (0:ℝ)).curry (atTop (α := ℕ)), i ∈ S at hS
  change ∀ᶠ i in nested, (i.1,2*i.2+1) ∈ S
  rw [nested,eventually_curry_iff]
  rw [eventually_curry_iff] at hS
  filter_upwards [hS] with s hs
  obtain ⟨n,hn⟩ := eventually_atTop.1 hs
  exact eventually_atTop.2 ⟨n,fun k hk => hn _ (by omega)⟩

theorem stage_even : ∀ᶠ i in (stages : Filter Run), Even (i.2+3) := by
  apply Eventually.filter_mono (Ultrafilter.of_le evenNested)
  change ∀ᶠ i in nested, Even (2*i.2+1+3)
  exact Eventually.of_forall fun i => ⟨i.2+2,by omega⟩

theorem stage_fst : Tendsto (Prod.fst : Run → ℝ) stages (𝓝[>] (0:ℝ)) := by
  refine (show Tendsto (Prod.fst : Run → ℝ) ((𝓝[>] (0:ℝ)).curry (atTop (α := ℕ))) _ from ?_).mono_left stages_le
  rw [tendsto_iff_forall_eventually_mem]
  intro s hs
  rw [eventually_curry_iff]
  exact (eventually_mem_set.mpr hs).mono fun x hx => Eventually.of_forall fun _ => hx

theorem stage_snd : Tendsto (Prod.snd : Run → ℕ) stages atTop :=
  (Tendsto.curry (f := fun (_ : ℝ) (L : ℕ) => L)
    (Eventually.of_forall fun _ => tendsto_id)).mono_left stages_le

theorem stage_pos : ∀ᶠ i in (stages : Filter Run), 0 < i.1 := stage_fst.eventually self_mem_nhdsWithin

theorem stage_zero : Tendsto (fun i : Run => i.1^2) stages (𝓝 0) := by
  simpa using (stage_fst.mono_right nhdsWithin_le_nhds).pow 2

theorem stage_choose {ι : Type} [Nonempty ι] {H : Run → ι → Prop}
    (h : ∃ᶠ i in (stages : Filter Run), ∃ x, H i x) :
    ∃ u : Run → ι, ∀ᶠ i in (stages : Filter Run), H i (u i) := by
  have he := Ultrafilter.frequently_iff_eventually.mp h
  choose! u hu using (show ∀ i, (∃ x, H i x) → ∃ x, H i x from fun _ h => h)
  exact ⟨u,he.mono hu⟩

theorem stage_compact {ι : Type} [TopologicalSpace ι] {S : Set ι} (hs : IsCompact S)
    {u : Run → ι} (h : ∀ᶠ i in (stages : Filter Run), u i ∈ S) :
    ∃ x ∈ S, Tendsto u stages (𝓝 x) := hs.ultrafilter_le_nhds' (stages.map u) h

def Arises (G : BulkOp) (w : Observer) :=
  ∃ v : Trial Run, v.L = Prod.snd ∧ Watches v stages w ∧
    Tendsto (v.loss G) stages (𝓝 0)

def Rapid (G : BulkOp) (w : Observer) :=
  ∃ v : Trial Run, v.L = Prod.snd ∧ Watches v stages w ∧
    Tendsto (fun i => v.loss G i / i.1^2) stages (𝓝 0)

variable {G A B : BulkOp} {w : Observer} {v : Trial Run}

theorem Arises.passive (h : Arises G w) (hg : LocalSum G) (hs : star G = G) : Passive G w := by
  obtain ⟨v,_,hw,he⟩ := h
  exact hw.passive hg hs he

theorem Rapid.arises (h : Rapid G w) : Arises G w := by
  obtain ⟨v,hn,hw,he⟩ := h
  refine ⟨v,hn,hw,?_⟩
  simpa only [mul_zero] using (he.mul stage_zero).congr' (f₂ := v.loss G)
    (stage_pos.mono fun i hi => div_mul_cancel₀ _ (pow_ne_zero _ hi.ne'))

end XY.Square.Pulse
