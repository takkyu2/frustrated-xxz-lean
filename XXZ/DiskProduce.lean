module

public import XXZ.DiskReach
public import XXZ.Macroscopic

/-!
# Controlling the slopes at zero and on the whole disk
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
  {P δ C : ℝ} {f : ℝ → ℝ}

theorem CheckAt.tighten (h : CheckAt f ε S)
    (hu : ∀ x : ℝ, ‖x‖ ≤ 1 → f x ≤ D + ε)
    (hc : f 0 ≤ c + ε)
    (hl : ∀ x : ℝ, ‖x‖ ≤ 1 → ∀ r ∈ ({a,b} : Set ℝ), c + x*r - ε ≤ f x) :
    Match c D a b (2*ε) S := by
  obtain ⟨F,hf,hg,hh⟩ := h
  refine ⟨F,hf,fun z hz => (hg z hz).trans (Real.exp_le_exp.mpr ?_),?_,
    fun x hx hx' d hd => le_trans (Real.exp_le_exp.mpr ?_) (hh x hx hx')⟩
  · linarith only [hu (turn z).re ((by simpa using Complex.abs_re_le_norm (turn z) : ‖(turn z).re‖ ≤ ‖turn z‖).trans (turn_small hz))]
  · have ht : (turn 1).re = 0 := by simp [turn]
    exact (hg 1 (by simp [right])).trans (Real.exp_le_exp.mpr (by rw [ht]; linarith))
  linarith only [hl _ (turn_bound hx') d hd]

open Waveform

theorem produce (hp : 0 < P)
    (hd : 0 < δ) (ht : 8*δ*Real.exp P ≤ ε)
    (d : ℕ) (hc : 0 ≤ C) (S : Finset ℝ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ (L : ℕ) (w : Waveform (Site L)),
      w.Regular P 1 s d C disc →
      (∀ z : ℂ, ‖z‖ ≤ 1 → w.Excess P s (s^2*volume L) δ z) →
      CheckAt (w.score s (s^2*volume L)) ε S := by
  filter_upwards [Frame.uniform d hc hd,self_mem_nhdsWithin] with s hs h₀ L w hw he
  change 0 < s at h₀
  have hb := mul_pos (pow_pos h₀ 2) (volume_pos L)
  obtain ⟨h,hen,ht',ho,hB⟩ := hw
  have hc' (z : ℂ) (hz : ‖z‖ ≤ 1) : w.Small P s (δ*(s^2*volume L)) z := by
    refine ⟨fun r hr => (hs L _ (hB z hz r hr)).1,fun t hu => ?_⟩
    have hh : ‖(t:ℂ)‖ ≤ P+1 := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu.1]
      linarith [hu.2]
    exact (hs L _ (hB z hz _ hh)).2 (h.valid _ _)
  have hm (z : ℂ) (hz : ‖z‖ ≤ 1) := Waveform.test hb hd (ho z) (he z hz)
  refine reach hp (h.rot _) hen (h.cont _) (h.flow _) ht' (score_cont h _ _) hb
    (a := crest w.G) (show 0 < 2*(δ*(s^2*volume L)) by positivity) ?_
    (fun z hz => cap h (hc' z hz) (hm z hz).1) ?_
  · nlinarith only [mul_le_mul_of_nonneg_right ht hb.le]
  intro x _ hx
  have hu : ‖(turnR x:ℂ)‖ ≤ 1 := by simpa using turn_bound hx
  have hv := hm _ hu
  rw [Complex.ofReal_re] at hv
  exact ⟨near h (mul_pos hd hb) (hc' _ hu) hv.2.2,earn h hp (hc' _ hu) hv.2.1⟩

structure Slopes (G : BulkOp) (A B : ℝ → BulkOp)
    (P c D a b ε δ : ℝ) : Prop where
  first : Varies A
  second : Varies B
  upper : ∀ x : ℝ, ‖x‖ ≤ 1 → ∀ w, Arises G w → w (A x) < D + ε
  center : ∀ w, Arises G w → w (A 0) < c + ε
  lower : ∀ x : ℝ, ∀ d ∈ ({a,b} : Set ℝ), ∃ w, Rapid G w ∧ c + x*d - ε < w (A x)
  correction : ∀ t ∈ Set.Icc 0 P, ∀ w, Arises G w → w (B t) < δ

theorem Slopes.bounds (h : Slopes G A B P c D a b ε δ) :
    ∀ᶠ i in (stages : Filter Run),
      (∀ x : ℝ, ‖x‖ ≤ 1 → slope G (A x) i ≤ D + ε) ∧ slope G (A 0) i ≤ c + ε ∧
      ∀ x : ℝ, ‖x‖ ≤ 1 → ∀ r ∈ ({a,b} : Set ℝ), c + x*r - ε ≤ slope G (A x) i := by
  have he := h.first (fun _ => 0) _ tendsto_const_nhds
  rw [eventually_and,eventually_and]
  refine ⟨?_,(upper_pick he G tendsto_const_nhds h.center).mono fun _ hi => hi.le,?_⟩
  · simp only [show ∀ x : ℝ, ‖x‖ ≤ 1 ↔ x ∈ Metric.closedBall (0:ℝ) 1 by simp]
    refine stage_uniform (isCompact_closedBall _ _) fun u x hx ht => ?_
    exact (upper_pick (h.first u _ ht) G tendsto_const_nhds
      (h.upper _ (by simpa using hx))).mono fun _ hi => hi.le
  simp only [show ∀ x : ℝ, ‖x‖ ≤ 1 ↔ x ∈ Metric.closedBall (0:ℝ) 1 by simp]
  refine stage_uniform (isCompact_closedBall _ _) fun u x hx ht => ?_
  have hl (d) (hd : d ∈ ({a,b} : Set ℝ)) :=
    lower_pick (h.first u _ ht) G (((ht.mul_const d).const_add c).sub_const ε) (h.lower x d hd)
  filter_upwards [hl a (by simp),hl b (by simp)] with i h₁ h₂ d hd
  rcases hd with (rfl|hd)
  · exact h₁.le
  rw [Set.mem_singleton_iff.mp hd]
  exact h₂.le

end Port

end XY.Square.Pulse
