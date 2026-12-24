module

public import XXZ.Realize

/-!
# Periodic comparison via finite products and uniform static tests
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator


/-- A fixed period is chosen before the accuracy demanded of the residual drift.
The local bounds can depend on that accuracy. -/
def Accessible (f : ℝ → ℝ) :=
  ∀ M : ℝ, 0 < M → ∀ ε : ℝ, 0 < ε →
    ∃ P : ℝ, 0 < P ∧ ∀ δ : ℝ, 0 < δ →
      ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∃ᶠ s in 𝓝[>] (0:ℝ),
        ∃ (L : ℕ) (w : Waveform (Site L)), w.Regular P M s d C ∧
        (∀ z : ℂ, ‖z‖ ≤ M → w.Excess P s (s^2*volume L) δ z) ∧
        ∀ x : ℝ, ‖x‖ ≤ M → |w.score s (s^2*volume L) x - f x| ≤ ε

theorem periodic {f : ℝ → ℝ} (hf : Continuous f) (h : Accessible f) :
    Ray.Envelope f := by
  refine Ray.finite_test ?_ ?_
  · intro R _
    obtain ⟨C,hC⟩ := (isCompact_Icc (a := 0) (b := R)).bddAbove_image hf.continuousOn
    exact ⟨C,fun x hx hx' => hC (Set.mem_image_of_mem _ ⟨hx.le,hx'⟩)⟩
  intro R hR ε hε S
  let M := R + ∑ x ∈ S, ‖x‖
  have hr : R ≤ M := le_add_of_nonneg_right (sum_nonneg fun _ _ => norm_nonneg _)
  have hr' (x) (hx : x ∈ S) : ‖x‖ ≤ M :=
    (single_le_sum (f := fun x => ‖x‖) (fun _ _ => norm_nonneg _) hx).trans
      (le_add_of_nonneg_left hR.le)
  obtain ⟨P,hp,hh⟩ := h M (hR.trans_le hr) (ε/2) (by positivity)
  let δ := ε/(16 * Real.exp P)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨d,C,hc,hs⟩ := hh δ hd
  have ht : 8*δ*Real.exp P ≤ ε/2 := by unfold δ; field_simp; norm_num
  have hb := Waveform.produce (f := f) hp hd ht hr hr' d hc
  obtain ⟨s,⟨L,w,hw,he,hf'⟩,hh'⟩ := (hs.and_eventually hb).exists
  simpa only [show 2*(ε/2) = ε by ring] using hh' L w hw he hf'

end XY.Square.Pulse
