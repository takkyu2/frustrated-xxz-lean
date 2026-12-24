module

public import XXZ.Iterated

/-!
# Upper and lower tests for small extensive perturbations in an iterated limit
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {G A B : BulkOp} {w : Observer} {v : Trial Run}

def Follows (F : Run → BulkOp) (A : BulkOp) := ∀ v : Trial Run, ∀ w : Observer,
  Watches v stages w → Tendsto (fun i => v.read (F i) i) stages (𝓝 (w A))

def slope (G A : BulkOp) (i : Run) :=
  (crest (G i.2 + i.1^2 • A i.2) - crest (G i.2))/(i.1^2 * volume i.2)

theorem trial_le (hv : v.L = Prod.snd) {i : Run} (hi : 0 < i.1) (G A : BulkOp) :
    v.read A i - v.loss G i / i.1^2 ≤ slope G A i := by
  have h := (crest_spec ((G + i.1^2 • A) (v.L i))).1.mean_le (v.unit i)
  have hh : v.read G i + i.1^2 * v.read A i ≤
      crest ((G + i.1^2 • A) (v.L i)) / volume (v.L i) := by
    rw [← read_scale,← read_add]
    exact div_le_div_of_nonneg_right h (volume_pos _).le
  unfold Trial.loss slope
  rcases v with ⟨L,m,hu⟩
  dsimp only at hv
  subst L
  simp only [Pi.add_apply,Pi.smul_apply] at hh
  have hp := volume_pos i.2
  field_simp at hh ⊢
  linarith

variable {F : Run → BulkOp}

theorem select_trial (G : BulkOp) (F : Run → BulkOp) :
    ∃ v : Trial Run, v.L = Prod.snd ∧ ∀ i : Run, 0 < i.1 →
      v.read (F i) i - v.loss G i / i.1^2 = slope G (F i) i := by
  choose ψ hu hh using fun i : Run => (crest_spec (G i.2 + i.1^2 • F i i.2)).2
  let v : Trial Run := ⟨Prod.snd,fun i => pureMoments (ψ i),fun i => pure_ensemble (hu i)⟩
  refine ⟨v,rfl,fun i hi => (trial_le (v := v) rfl hi G (F i)).antisymm ?_⟩
  have he := hh i
  rw [val_add,val_scale] at he
  simp only [slope,Trial.loss,Trial.read,v,mean,moment_pure]
  unfold val at he
  have hp := volume_pos i.2
  field_simp
  linarith

theorem upper_pick (h : Follows F A) (G : BulkOp)
    {b : Run → ℝ} {a : ℝ} (ht : Tendsto b stages (𝓝 a))
    (hc : ∀ w, Arises G w → w A < a) :
    ∀ᶠ i in (stages : Filter Run), slope G (F i) i < b i := by
  by_contra! hbad
  obtain ⟨v,hv,hx⟩ := select_trial G F
  obtain ⟨w,hw⟩ := observe v stages
  have he : ∀ᶠ i in (stages : Filter Run),
      b i ≤ v.read (F i) i ∧ v.loss G i ≤ (v.read (F i) i - b i)*i.1^2 := by
    filter_upwards [stage_pos,hbad] with i hi hle
    have hk := hx i hi
    have hp := pow_pos hi 2
    constructor
    · linarith [div_nonneg (v.loss_nonneg G i) hp.le]
    exact (div_le_iff₀ hp).mp (by linarith)
  have hl : Arises G w := by
    refine ⟨v,hv,hw,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa only [mul_zero] using ((h v w hw).sub ht).mul stage_zero)
      (Eventually.of_forall fun i => v.loss_nonneg G i) (he.mono fun _ hi => hi.2)⟩
  exact (hc w hl).not_ge (le_of_tendsto_of_tendsto ht (h v w hw) (he.mono fun _ hi => hi.1))

theorem lower_pick (h : Follows F A) (G : BulkOp)
    {b : Run → ℝ} {a : ℝ} (ht : Tendsto b stages (𝓝 a))
    (hc : ∃ w, Rapid G w ∧ a < w A) :
    ∀ᶠ i in (stages : Filter Run), b i < slope G (F i) i := by
  obtain ⟨w,⟨v,hv,hw,he⟩,hl⟩ := hc
  have hh := (h v w hw).sub he
  rw [sub_zero] at hh
  filter_upwards [stage_pos,ht.eventually_lt hh hl] with i hi hk
  exact hk.trans_le (trial_le hv hi _ _)

end XY.Square.Pulse
