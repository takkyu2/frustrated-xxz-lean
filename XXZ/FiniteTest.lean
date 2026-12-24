module

public import XXZ.EnvelopeLimit

/-!
# Recovering a real envelope from tests on finite sets of source strengths
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ray

open Metric


def Approx (f : ℝ → ℝ) (R ε : ℝ) (S : Finset ℝ) :=
  ∃ F : ℂ → ℂ, DifferentiableOn ℂ F right ∧
    (∀ z ∈ right, ‖z‖ ≤ R → ‖F z‖ ≤ Real.exp (f z.re + ε)) ∧
    ∀ x ∈ S, 0 < x → Real.exp (f x - ε) ≤ ‖F x‖

theorem finite_test {f : ℝ → ℝ} (hc : ∀ R : ℝ, 0 < R → ∃ C, ∀ x : ℝ, 0 < x → x ≤ R → f x ≤ C)
    (h : ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∀ S : Finset ℝ, Approx f R ε S) :
    Envelope f := by
  let I := ℕ × Finset ℝ
  let R (i : I) := (i.1:ℝ)+1
  have hn : Tendsto (fun i : I => i.1) atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop ((n,∅):I)] with i hi
    exact hi.1
  have hu : Tendsto R atTop atTop := by
    apply tendsto_atTop_mono _ (tendsto_natCast_atTop_atTop.comp hn)
    exact fun i => le_add_of_nonneg_right zero_le_one
  have hv : Tendsto (fun i => (R i)⁻¹) atTop (𝓝 0) := hu.inv_tendsto_atTop
  have hp (i) : 0 < R i := by unfold R; positivity
  have hh (i) := h (R i) (hp i) _ (inv_pos.mpr (hp i)) i.2
  unfold Approx at hh
  choose F hd he hl using hh
  have hx (z : ℂ) (hz : z ∈ right) : ∀ᶠ i in atTop,
      ‖F i z‖ ≤ Real.exp (f z.re + (R i)⁻¹) :=
    (hu.eventually (eventually_ge_atTop _)).mono (fun i hi => he i z hz hi)
  refine envelope_of_limit (F := F) (l := atTop) (bounded_of_exp ?_)
    (Eventually.of_forall hd) ?_ ?_
  · intro M hM
    obtain ⟨C,hC⟩ := hc M hM
    refine ⟨C+1,?_⟩
    filter_upwards [hu.eventually (eventually_ge_atTop M),
      hv.eventually (gt_mem_nhds zero_lt_one)] with i hi hi' z hz hzr
    exact (he i z hz (hzr.trans hi)).trans (Real.exp_le_exp.mpr (add_le_add
      (hC z.re hz ((Complex.re_le_norm z).trans hzr)) (le_of_lt hi')))
  · intro x hxp
    have hm := (tendsto_const_nhds (x := f x) |>.sub hv).rexp
    have hM := (tendsto_const_nhds (x := f x) |>.add hv).rexp
    rw [sub_zero] at hm
    rw [add_zero] at hM
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hm hM ?_ (hx x (real_mem hxp))
    filter_upwards [eventually_ge_atTop ((0,{x}):I)] with i hi
    exact hl i x (hi.2 (Finset.mem_singleton_self _)) hxp
  intro z hz b hb
  filter_upwards [hx z hz,hv.eventually (gt_mem_nhds (sub_pos.mpr hb))] with i hi hk
  exact hi.trans (Real.exp_le_exp.mpr (by change (R i)⁻¹ < b - f z.re at hk; linarith))

end XY.Square.Ray
