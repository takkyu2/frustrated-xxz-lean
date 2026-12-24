module

public import XXZ.AlignedState

/-!
# Selection at fixed neutral data and extremal condensate amplitude
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Selection

open Switch XY.Square.Dynamic Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

open Pulse Expansion Real
variable {t K μ : ℝ} {η : State} {A B : Spot} {q : Box t K μ}
variable {X : Type} [Fintype X] {κ : Type} [Fintype κ] {ε C z : ℝ}

variable {a : Series t K μ η} {F : ℕ → Spot}

variable {ω : State}

theorem Agrees.condensed (h : Agrees ω η) : condensate ω = condensate η := by
  have he (x y : Cell) : corr ω x y = corr η x y :=
    h _ (by simp [charge])
  simp only [condensate,window,he]

theorem real_phase (ω : State) : ∃ w : ℂ, ‖w‖ = 1 ∧ (amplitude (phase w ω)).re = ‖amplitude ω‖ := by
  by_cases hn : amplitude ω = 0
  · exact ⟨1,norm_one,by rw [phase_amplitude,hn]; simp⟩
  let w := (‖amplitude ω‖ : ℂ) / amplitude ω
  have hw : ‖w‖ = 1 := by
    unfold w
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _),
      div_self (norm_ne_zero_iff.mpr hn)]
  exact ⟨w,hw,by rw [phase_amplitude,show w * amplitude ω = _ from div_mul_cancel₀ _ hn,
    Complex.ofReal_re]⟩

theorem aligned_choice (ht : 0 < t) (hw : Extremal t K μ ω) :
    ∃ η, AlignedState t K μ η ∧ Agrees ω η ∧ (amplitude η).re = ‖amplitude ω‖ := by
  obtain ⟨w,hu,hv⟩ := real_phase ω
  obtain ⟨η,hs,he,hne,hl⟩ := select_series ht (hw.1.phase hu)
  rw [hv] at hl
  have hh : Agrees ω η := fun u h => (phase_neutral hu ω u h).symm.trans (hne u h)
  have hc := hh.condensed.symm.trans hw.condensed
  have hz : (amplitude η).re = ‖amplitude ω‖ := by
    refine le_antisymm ((Complex.re_le_norm _).trans ?_) hl
    exact le_of_sq_le_sq ((amplitude_le he.1).trans_eq hc) (norm_nonneg _)
  exact ⟨η,⟨hs,he,by rw [hz,hc],(norm_nonneg _).trans hl⟩,hh,hz⟩

theorem AlignedState.limit (h : AlignedState t K μ η) (ht : 0 < t) (x y : Cell) :
    Tendsto (fun n => rest t K μ (Pulse.exciter false x + Pulse.exciter false y) n η)
      atTop (𝓝 0) := ((h.skew ht x).add (h.skew ht y)).limit h.minimum
        ((Pulse.drive false x).add (Pulse.drive false y))


end XY.Square.Selection
