module

public import XXZ.DiskProduce
public import XXZ.Retune

/-!
# Analytic comparison with two competing rapid preparations
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

open Ray

namespace Port

variable {a b c D ε : ℝ} {S : Finset ℝ}

variable {G : BulkOp} {A B : ℝ → BulkOp} {W : (L : ℕ) → Waveform (Site L)}
  {P δ C : ℝ}

theorem Slopes.guard (h : Slopes G A B P c D a b ε δ) (hd : 0 < δ) :
    ∀ᶠ i in (stages : Filter Run), ∀ x : ℝ, ‖x‖ ≤ 1 → ∀ t ∈ Set.Icc 0 P,
      slope G (A x + B t) i ≤ slope G (A x) i + δ := by
  have hs := (isCompact_closedBall (0:ℝ) 1).prod (isCompact_Icc (a := 0) (b := P))
  suffices hh : ∀ᶠ i in (stages : Filter Run), ∀ p ∈
      Metric.closedBall (0:ℝ) 1 ×ˢ Set.Icc (0:ℝ) P,
      slope G (A p.1 + B p.2) i ≤ slope G (A p.1) i + δ by
    filter_upwards [hh] with i hi x hx t ht
    exact hi (x,t) ⟨by simpa using hx,ht⟩
  refine stage_uniform hs ?_
  intro u p hp ht
  exact guard_pick (h.first _ _ (continuous_fst.continuousAt.tendsto.comp ht)) (h.second _ _ (continuous_snd.continuousAt.tendsto.comp ht)) G
    (h.lower _ a (by simp)) (h.correction _ hp.2) hd

theorem certify (hr : Recipe G W A B P 1 disc) (hs : Slopes G A B P c D a b ε δ)
    (hp : 0 < P) (hd : 0 < δ) (ht : 8*δ*Real.exp P ≤ ε) (S : Finset ℝ) :
    Match c D a b (2*ε) S := by
  obtain ⟨d,C,hc,h⟩ := hr.regular
  obtain ⟨i,hi,hu,hv,h₀,hh,hn⟩ := (stage_even.and (hs.bounds.and ((hs.guard hd).and
    (stage_pos.and ((stage_fst.eventually h).and
      (stage_fst.eventually (produce hp hd ht d hc S))))))).exists
  have he : ∀ z : ℂ, ‖z‖ ≤ 1 → (W i.2).Excess P i.1 (i.1^2*volume i.2) δ z := by
    intro z hz t ht'
    rw [hr.main,hr.extra,add_assoc,← smul_add]
    have he := hv z.re ((Complex.abs_re_le_norm _).trans hz) t ht'
    have hh := mul_pos (pow_pos h₀ 2) (volume_pos i.2)
    simp only [slope,Pi.add_apply] at he
    have hp' := volume_pos i.2
    field_simp at he
    linarith
  have hk := hn i.2 _ (hh i.2 hi) he
  have hs' : (W i.2).score i.1 (i.1^2*volume i.2) = fun x => slope G (A x) i := by
    funext x
    rw [Waveform.score,hr.main,hr.base,Complex.ofReal_re]
    rfl
  rw [hs'] at hk
  exact hk.tighten hu.1 hu.2.1 hu.2.2

variable {ι : Type} [Fintype ι] {N : ι → Note} {U : Signal} {J : ℝ → BulkOp}

structure Contest (G : BulkOp) (J : ℝ → BulkOp) (c D a b ε : ℝ) (N : ι → Note) : Prop where
  ok : ∀ i, (N i).Works
  upper : ∀ x : ℝ, ‖x‖ ≤ 1 → ∀ w, Arises G w → w (J x) + tune G N w < D + ε
  center : ∀ w, Arises G w → w (J 0) + tune G N w < c + ε
  lower : ∀ x : ℝ, ∀ r ∈ ({a,b} : Set ℝ), ∃ w, Rapid G w ∧
    c + x*r - ε < w (J x) + tune G N w

structure Supports (G : BulkOp) (U : Signal) (J : ℝ → BulkOp) : Prop where
  localG : LocalSum G
  self : star G = G
  regular : ∃ B', Mode U B'
  varies : Varies J
  target : ∀ z, sym (U z) = J z.re
  runs : ∀ {ι : Type} [Fintype ι] {P : ℝ} {T : ι → Tone},
    Chord G T P → (∀ i, Allowed (T i).X ∧ Allowed (T i).Y) → Runs G (force T) U P disc

theorem Contest.slopes (h : Contest G J c D a b ε N)
    (hc : Supports G U J) (he : 0 < ε) (hd : 0 < δ) (hl : Locked N P) :
    ∃ T : ι → Tone, Chord G T P ∧ (∀ i, Allowed (T i).X ∧ Allowed (T i).Y) ∧
      Slopes G (fun x => J x + effect T) (fun t => fine G (leftOver T t)) P c D a b (2*ε) δ := by
  obtain ⟨η,hη,hs⟩ := distribute he ι
  let b := min η (δ/2/4^(Fintype.card ι))
  have hb : 0 < b := by unfold b; positivity
  choose T ht hv hy hk using fun i => (h.ok i).make hc.localG hc.self hb
  have hh : Chord G T P := by
    refine ⟨ht,fun i => ?_,fun i j hij => hl.2 ?_⟩
    · rw [hv]; exact hl.1 _
    exact (hv i).symm.trans (hij.trans (hv j))
  have hm (w : Observer) (hw : Arises G w) :
      |w (effect T) - tune G N w| ≤ ε := by
    rw [effect,map_sum]
    exact hs _ (fun i => (N i).term G w) fun i =>
      (hk i w (hw.passive hc.localG hc.self)).2.trans (min_le_left _ _)
  refine ⟨T,hh,hy,hc.varies.add (Varies.const hh.local_effect),hh.variation hc.localG,?_,?_,?_,?_⟩
  · intro x hx w hw
    rw [map_add]
    linarith only [(abs_le.mp (hm _ hw)).2,h.upper _ hx _ hw]
  · intro w hw
    rw [map_add]
    linarith only [(abs_le.mp (hm _ hw)).2,h.center _ hw]
  · intro x r hr
    obtain ⟨w,hw,hx'⟩ := h.lower x _ hr
    exact ⟨w,hw,by rw [map_add]; linarith only [(abs_le.mp (hm _ hw.arises)).1,hx']⟩
  intro t _ w hw
  have hu := hw.passive hc.localG hc.self
  apply (hh.guard hu hb.le (fun i => (hk i w hu).1) t).trans_lt
  have h₀ : b ≤ δ/2/4^(Fintype.card ι) := min_le_right _ _
  rw [le_div_iff₀ (by positivity)] at h₀
  linarith

end Port

end XY.Square.Pulse
