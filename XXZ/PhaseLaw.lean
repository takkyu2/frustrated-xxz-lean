module

public import XXZ.ChargedWord
public import XXZ.FieldCoherence

/-!
# Unique Borel mixtures on the complete circle of extremal minimizers
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Mixing

open MeasureTheory

variable {t K μ : ℝ} {ω η ξ : State} {p q : ProbabilityMeasure Circle}


theorem rotate_max (h : Extremal t K μ η) (z : Circle) :
    Extremal t K μ (numberRotation η z) := by
  rw [rotation_eq]
  exact h.phase (Circle.norm_coe z)

theorem orbit (ht : 0 < t) (hk : |K| ≤ 2*t) (ha : Agree t K μ)
    (he : Extremal t K μ η) (hw : Extremal t K μ ω) :
    ω ∈ Set.range (numberRotation η) := by
  by_cases hh : amplitude η = 0
  · have hm : M t K μ = 0 := by
      have hv := ha.M_sq he.1
      rw [he.condensed,hh,norm_zero] at hv
      nlinarith only [hv]
    exact ⟨1,Upper.unique_zero ht hk hm (rotate_max he 1).1 hw.1⟩
  let z := amplitude ω / amplitude η
  have hz : ‖z‖ = 1 := by
    rw [norm_div,ha.radius he.1 hw,← ha.radius he.1 he,div_self (norm_ne_zero_iff.mpr hh)]
  let u : Circle := ⟨z,by change z ∈ Metric.sphere (0:ℂ) 1; simpa using hz⟩
  refine ⟨u,?_⟩
  rw [rotation_eq]
  have hu : amplitude (phase u η) = amplitude ω :=
    (phase_amplitude _ _).trans (div_mul_cancel₀ _ hh)
  apply ha.phase_unique (he.phase hz) hw _ hu
  rw [phase_amplitude]
  exact mul_ne_zero (Circle.coe_ne_zero u) hh

theorem representation (ht : 0 < t) (hk : |K| ≤ 2*t) (ha : Agree t K μ) :
    ∃ η : State, Extremal t K μ η ∧ amplitude η = ((M t K μ / 2 : ℝ) : ℂ) ∧
      (∀ ω, Extremal t K μ ω ↔ ∃ z : Circle, numberRotation η z = ω) ∧
      (∀ ω, Minimizes t K μ ω ↔ ∃ p, phaseMixture η p = ω) ∧
      (0 < M t K μ → Function.Injective (phaseMixture η)) := by
  obtain ⟨η,he,hm,_⟩ := M_attained t K μ
  have hx := Upper.max_value (show η ∈ Upper.top t K μ from ⟨he.1,hm⟩)
  refine ⟨η,he,hx,fun ω => ⟨orbit ht hk ha he,?_⟩,fun ω => ⟨?_,?_⟩,?_⟩
  · rintro ⟨z,rfl⟩
    exact rotate_max he z
  · exact represent (rotation_cont η) (fun _ => orbit ht hk ha he)
  · rintro ⟨p,rfl⟩
    exact blend_mem (rotation_cont η) (min_compact t K μ) (convex_min t K μ)
      (fun z => (rotate_max he z).1) p
  intro hp p q h
  exact unique he (by rw [hx]; exact_mod_cast (half_pos hp).ne') h

theorem main (ht : 0 < t) (hk : |K| < 2*t ∨ (K = 2*t ∧ μ ≠ 4*t)) :
    ∃ η : State, Extremal t K μ η ∧ amplitude η = ((M t K μ / 2 : ℝ) : ℂ) ∧
      (∀ ω, Extremal t K μ ω ↔ ∃ z : Circle, numberRotation η z = ω) ∧
      (∀ ω, Minimizes t K μ ω ↔ ∃ p, phaseMixture η p = ω) ∧
      (0 < M t K μ → Function.Injective (phaseMixture η)) := by
  rcases hk with hk | ⟨rfl,hn⟩
  · exact representation ht hk.le (Selection.plane_agreement ht hk μ)
  exact representation ht (abs_of_pos (by positivity : 0 < 2*t)).le (Pulse.Iso.field_agree ht hn)

end Mixing

end XY.Square
