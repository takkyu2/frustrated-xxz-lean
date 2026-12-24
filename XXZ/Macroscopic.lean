module

public import XXZ.SlopeGuard

/-!
# Perturbation bounds on compact sets of fields and phases
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {G : BulkOp} {A B : ℝ → BulkOp} {W : (L : ℕ) → Waveform (Site L)}
  {f : ℝ → ℝ} {ε δ M P : ℝ}

def Varies (A : ℝ → BulkOp) :=
  ∀ u : Run → ℝ, ∀ x, Tendsto u stages (𝓝 x) → Follows (fun i => A (u i)) (A x)

structure Static (G : BulkOp) (A B : ℝ → BulkOp) (f : ℝ → ℝ) (M P ε δ : ℝ) : Prop where
  first : Varies A
  second : Varies B
  upper : ∀ x : ℝ, ‖x‖ ≤ M → ∀ w, Arises G w → w (A x) < f x + ε
  lower : ∀ x : ℝ, ‖x‖ ≤ M → ∃ w, Rapid G w ∧ f x - ε < w (A x)
  correction : ∀ t ∈ Set.Icc 0 P, ∀ w, Arises G w → w (B t) < δ

theorem Static.first_bound (h : Static G A B f M P ε δ) (hf : Continuous f) :
    ∀ᶠ i in (stages : Filter Run), ∀ x : ℝ, ‖x‖ ≤ M → |slope G (A x) i - f x| ≤ ε := by
  simp only [show ∀ x : ℝ, ‖x‖ ≤ M ↔ x ∈ Metric.closedBall (0:ℝ) M by simp]
  refine stage_uniform (isCompact_closedBall (0:ℝ) M) ?_
  intro u x hx ht
  have hu := h.first u x ht
  have hv := (hf.tendsto x).comp ht
  have hl := lower_pick hu G (hv.sub_const ε) (h.lower x (by simpa using hx))
  have hh := upper_pick hu G (hv.add_const ε) (h.upper x (by simpa using hx))
  filter_upwards [hl,hh] with i hi hk
  simp only [Function.comp_apply] at hi hk
  rw [abs_le]; constructor <;> linarith

theorem Static.second_bound (h : Static G A B f M P ε δ) (hd : 0 < δ) :
    ∀ᶠ i in (stages : Filter Run), ∀ x : ℝ, ‖x‖ ≤ M → ∀ t ∈ Set.Icc 0 P,
      slope G (A x + B t) i ≤ slope G (A x) i + δ := by
  have hs := (isCompact_closedBall (0:ℝ) M).prod (isCompact_Icc (a := 0) (b := P))
  suffices hh : ∀ᶠ i in (stages : Filter Run), ∀ p ∈
      Metric.closedBall (0:ℝ) M ×ˢ Set.Icc (0:ℝ) P,
      slope G (A p.1 + B p.2) i ≤ slope G (A p.1) i + δ by
    filter_upwards [hh] with i hi x hx t ht
    exact hi (x,t) ⟨by simpa using hx,ht⟩
  refine stage_uniform hs ?_
  intro u p hp ht
  exact guard_pick (h.first _ _ (continuous_fst.continuousAt.tendsto.comp ht)) (h.second _ _ (continuous_snd.continuousAt.tendsto.comp ht)) G
    (h.lower _ (by simpa using hp.1)) (h.correction _ hp.2) hd

structure Recipe (G : BulkOp) (W : (L : ℕ) → Waveform (Site L)) (A B : ℝ → BulkOp)
    (P M : ℝ) (Ω : Set ℂ := Ray.right) : Prop where
  base : ∀ L, (W L).G = G L
  main : ∀ (L) (s : ℝ) (z : ℂ), (W L).Objective s z = G L + s^2 • A z.re L
  extra : ∀ (L) (z : ℂ) (t : ℝ), ((W L).atTime z t).correction = B t L
  regular : ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ L, Even (L+3) → (W L).Regular P M s d C Ω

theorem Recipe.access (hr : Recipe G W A B P M) (hs : Static G A B f M P ε δ)
    (hf : Continuous f) (hd : 0 < δ) :
    ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∃ᶠ s in 𝓝[>] (0:ℝ),
      ∃ (L : ℕ) (w : Waveform (Site L)), w.Regular P M s d C ∧
        (∀ z : ℂ, ‖z‖ ≤ M → w.Excess P s (s^2*volume L) δ z) ∧
        ∀ x : ℝ, ‖x‖ ≤ M → |w.score s (s^2*volume L) x - f x| ≤ ε := by
  obtain ⟨d,C,hc,h⟩ := hr.regular
  refine ⟨d,C,hc,?_⟩
  intro hno
  obtain ⟨i,hi,hu,hv,h₀,hh,hn⟩ := (stage_even.and ((hs.first_bound hf).and ((hs.second_bound hd).and
    (stage_pos.and ((stage_fst.eventually h).and (stage_fst.eventually hno)))))).exists
  refine hn ⟨i.2,W i.2,hh _ hi,?_,?_⟩
  · intro z hz t ht
    rw [hr.main,hr.extra,add_assoc,← smul_add]
    have he := hv z.re ((Complex.abs_re_le_norm _).trans hz) t ht
    have hp := mul_pos (pow_pos h₀ 2) (volume_pos i.2)
    simp only [slope,Pi.add_apply] at he
    have hp' := volume_pos i.2
    field_simp at he
    linarith
  intro x hx
  rw [Waveform.score,hr.main,hr.base,Complex.ofReal_re]
  exact hu x hx

end XY.Square.Pulse
