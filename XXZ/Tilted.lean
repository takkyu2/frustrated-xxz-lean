module

public import XXZ.Faces

/-!
# Auxiliary pressure with transverse field, with no restriction on the parity of the tori
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ray

open Metric

variable {t K μ x : ℝ} {L : ℕ}

theorem normalized_lower (ht : 0 < t) (K μ : ℝ) (hx : 0 ≤ x) (L : ℕ) :
    -(low t K μ x L / volume L) ≤ boxPressure t K μ L + x*2 := by
  obtain ⟨E,ψ,hg,hw⟩ := uniform_field ht K μ hx L
  have hl := Square.UniformWave.lower hw hg.unit t K μ
  have hh := (Complex.re_le_norm (amplitude (inBox L ψ))).trans
    (inBox_bound hg.unit [(0,false)])
  rw [← eq_low hg,← hg.value hw]
  linarith only [hl,mul_le_mul_of_nonneg_left hh hx]

theorem tilted_limit (ht : 0 < t) (K μ : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun L => -(low t K μ x L / volume L)) atTop (𝓝 (tilt t K μ x)) := by
  apply tendsto_of_subseq_tendsto
  intro L hL
  choose E ψ hg hw using fun n => uniform_field ht K μ hx (L n)
  obtain ⟨ω,_,u,hu,hw'⟩ := bounded_compact.tendsto_subseq
    (x := fun n => inBox (L n) (ψ n))
    (fun n => mem_bounded.mpr (inBox_bound (hg n).unit))
  have hL' := hL.comp hu.tendsto_atTop
  have ht' : TI ω := by
    refine averaged_limit (ψ := fun n => ψ (u n)) hL' (fun n => (hg _).unit) ?_
    simp only [fun n => average_eq_of_invariant _ _ (hw n)]
    exact hw'
  let g := fun η => densityEnergy t K μ η - 2*x*(amplitude η).re
  have hc : Continuous g := (continuous_densityEnergy t K μ).sub (continuous_const.mul
    (Complex.continuous_re.comp (continuous_apply _)))
  have htend := (hc.tendsto ω).comp hw'
  have he : g ω = -tilt t K μ x := by
    obtain ⟨v,hv,hval,hhi⟩ := tilt_max t K μ x
    have ha : g ω ≤ g v + 0 :=
      le_of_tendsto_of_tendsto htend ((boundary_zero t K).comp hL' |>.const_add (g v))
        (Eventually.of_forall fun n => (hg _).compare (hw _) hv)
    have hb := hhi ω ht'
    rw [transverse_eq ht'.1] at hb
    rw [transverse_eq hv.1] at hval
    unfold g at *
    linarith
  rw [he] at htend
  refine ⟨u,?_⟩
  have hneg := htend.neg
  rw [neg_neg] at hneg
  apply hneg.congr'
  filter_upwards with n
  change -g (inBox (L (u n)) (ψ (u n))) = _
  unfold g
  rw [(hg _).value (hw _),eq_low (hg _)]

theorem tilted_envelope (ht : 0 < t) (hk : |K| ≤ 2*t) (μ b : ℝ) :
    Envelope (fun x => tilt t K μ x + b) := by
  apply Envelope.limit (a := fun L x => (volume L)⁻¹ * -low t K μ x L + b) (l := atTop)
    (fun L => finite_envelope ht.le hk μ L (inv_nonneg.mpr (volume_pos _).le) b)
  · intro x hx
    simpa only [mul_neg,← div_eq_inv_mul] using
      (tilted_limit ht K μ hx.le).add_const b
  intro R _
  refine ⟨pressure t K μ + 1 + R*2 + b,?_⟩
  filter_upwards [(box_pressure_limit t K μ).eventually
    (gt_mem_nhds (show pressure t K μ < pressure t K μ + 1 by linarith))]
    with L hL x hx hx'
  rw [mul_neg,← div_eq_inv_mul]
  change boxPressure t K μ L < _ at hL
  linarith [normalized_lower ht K μ hx.le L]

end XY.Square.Ray
