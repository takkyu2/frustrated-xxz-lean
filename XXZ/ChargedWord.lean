module

public import XXZ.CirclePowers

/-!
# Charged local words recover every angular Fourier coefficient
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Mixing

open MeasureTheory

variable {t K μ : ℝ} {ω η ξ : State} {p q : ProbabilityMeasure Circle}


theorem rotation_eq (η : State) (z : Circle) : numberRotation η z = phase (z:ℂ) η := by
  funext w
  rw [numberRotation,phase,rotate,phase_constant (Circle.norm_coe z)]
  rfl

theorem rotation_cont (η : State) : Continuous (numberRotation η) :=
  continuous_pi fun w => (harmonic (-charge w)).continuous.mul continuous_const

theorem extend_word (h : Extremal t K μ η) {u v : Word Cell} (hu : η u ≠ 0) (hv : η v ≠ 0) :
    ∃ w, diff w = diff u + diff v ∧ η w ≠ 0 := by
  by_contra! he
  have hz (x : Cell) : η (u ++ plane.word x v) = 0 :=
    he _ (by rw [diff_add,Shifts.word,diff_relabel])
  have hh := h.ergodic.cluster u v
  simp only [hz,sample_const] at hh
  exact mul_ne_zero hu hv (tendsto_nhds_unique hh tendsto_const_nhds)

theorem all_words (h : Extremal t K μ η) (ha : amplitude η ≠ 0) (n : ℤ) :
    ∃ w, diff w = n ∧ η w ≠ 0 := by
  induction n using Int.induction_on with
  | zero => exact ⟨[],rfl,by rw [h.1.1.1.valid.unit]; exact one_ne_zero⟩
  | succ n ih =>
    obtain ⟨u,hu,hv⟩ := ih
    have hp : η [(0,true)] ≠ 0 := by
      rw [creation_amplitude h.1.1.1]
      exact (map_ne_zero _).mpr ha
    rw [← hu]
    exact extend_word h hv hp
  | pred n ih =>
    obtain ⟨u,hu,hv⟩ := ih
    have hp : η [(0,false)] ≠ 0 := ha
    rw [← hu,sub_eq_add_neg]
    exact extend_word h hv hp

theorem recover (η : State) (p : ProbabilityMeasure Circle) (w : Word Cell) :
    phaseMixture η p w = averageLaw p (harmonic (-charge w)) * η w := by
  unfold phaseMixture numberRotation
  rw [integral_mul_const]
  rfl

theorem unique (h : Extremal t K μ η) (ha : amplitude η ≠ 0)
    (he : phaseMixture η p = phaseMixture η q) : p = q := by
  apply law_ext
  intro n
  obtain ⟨w,hw,hv⟩ := all_words h ha (-n)
  have hh := congrFun he w
  change charge w = -n at hw
  rw [recover,recover,hw,neg_neg] at hh
  exact mul_right_cancel₀ hv hh

end Mixing

end XY.Square
