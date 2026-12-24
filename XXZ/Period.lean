module

public import XXZ.CornerNorm

/-!
# Holomorphic bounds for the growth of a stable period, without a simplicity assumption
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ray

open Metric

open Disk Upper NormedSpace
open scoped Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {A B : Op X}

structure Period (U : ℂ → Op X) : Prop where
  diff : DifferentiableOn ℂ U right
  good : ∀ z ∈ right, Good (U z)
  real : ∀ x : ℝ, 0 < x → (U x).IsHermitian

def Shield (p : ℂ → ℝ) :=
  ∃ F : ℂ → ℂ, DifferentiableOn ℂ F right ∧
    (∀ z ∈ right, ‖F z‖ ≤ Real.exp (p z)) ∧ ∀ x : ℝ, 0 < x → ‖F x‖ = Real.exp (p x)

variable {U : ℂ → Op X} {a : ℝ}

theorem Period.powers (h : Period U) (a b : ℝ) (n : ℕ) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F right ∧
      ∀ z ∈ right, ‖F z‖ = Real.exp
        ((a/(2:ℝ)^n) * Real.log ‖read X (U z ^ (2^n:ℕ))‖ + b) := by
  have hd : DifferentiableOn ℂ (fun z => read X (U z ^ (2^n:ℕ))) right :=
    (read X).differentiable.comp_differentiableOn (h.diff.pow _)
  exact exponential_power hd (fun z hz => read_ne (good_pow (h.good z hz) _)) _ _

theorem Period.shield (h : Period U) (ha : 0 ≤ a) (b : ℝ) :
    Shield (fun z => a * Real.log ‖U z‖ + b) := by
  choose F hd he using h.powers a b
  obtain ⟨C,hC,hc⟩ := norm_control X
  let p (z : ℂ) := a * Real.log ‖U z‖ + b
  let e (n : ℕ) := a / (2:ℝ)^n * C
  have ht : Tendsto e atTop (𝓝 0) := by
    simpa [e] using (tendsto_const_nhds (x := a) |>.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2 by norm_num))).mul_const C
  have hu (n : ℕ) (z : ℂ) (hz : z ∈ right) :
      ‖F n z‖ ≤ Real.exp (p z + e n) := by
    rw [he _ _ hz,Real.exp_le_exp]
    have hh := good_pow (h.good z hz) (2^n:ℕ)
    have hk := Real.log_le_log (norm_pos_iff.mpr hh.unit.ne_zero)
      (norm_pow_le (U z) (2^n:ℕ))
    rw [Real.log_pow] at hk
    push_cast at hk
    have hl := (abs_le.mp (hc _ hh)).2
    have hv := mul_le_mul_of_nonneg_left (show Real.log ‖read X (U z ^ (2^n:ℕ))‖ ≤
      (2:ℝ)^n * Real.log ‖U z‖ + C by linarith) (show 0 ≤ a/(2:ℝ)^n by positivity)
    rw [mul_add,← mul_assoc,div_mul_cancel₀ _ (by positivity)] at hv
    unfold p e
    linarith
  have hl (n : ℕ) (x : ℝ) (hx : 0 < x) :
      Real.exp (p x - e n) ≤ ‖F n x‖ := by
    rw [he _ _ (real_mem hx),Real.exp_le_exp]
    have hh := good_pow (h.good x (real_mem hx)) (2^n:ℕ)
    have hv := mul_le_mul_of_nonneg_left ((abs_le.mp (hc _ hh)).1)
      (show 0 ≤ a/(2:ℝ)^n by positivity)
    rw [norm_dyadic (h.real x hx),Real.log_pow,mul_sub,← mul_assoc] at hv
    push_cast at hv
    unfold p e
    field_simp at hv ⊢
    linarith
  have hb : BoundedNear atTop F right := by
    intro z hz
    have hp : ContinuousAt p z := by
      exact (continuousAt_const.mul ((h.diff.continuousOn.continuousAt
        (open_right.mem_nhds hz)).norm.log
        (norm_ne_zero_iff.mpr (h.good z hz).unit.ne_zero))).add continuousAt_const
    obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp (inter_mem (open_right.mem_nhds hz)
      (hp.preimage_mem_nhds (gt_mem_nhds (by linarith : p z < p z + 1))))
    refine ⟨r,hr,fun _ hw => (hs hw).1, Real.exp (p z + 1 + 1),?_⟩
    filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with n hn w hw
    exact (hu n w (hs hw).1).trans (Real.exp_le_exp.mpr
      (add_le_add (le_of_lt (hs hw).2) (le_of_lt hn)))
  obtain ⟨u,G,hu',hg,hg'⟩ := normal open_right hb (Eventually.of_forall hd)
  have hb' (z) (hz : z ∈ right) : ‖G z‖ ≤ Real.exp (p z) := by
    have hv := le_of_tendsto_of_tendsto (hg' _ hz).norm
      (((tendsto_const_nhds (x := p z) |>.add ht).rexp).mono_left hu')
      (Eventually.of_forall fun n => hu n _ hz)
    simpa using hv
  refine ⟨G,hg,hb',fun x hx => le_antisymm (hb' x (real_mem hx)) ?_⟩
  have hv := le_of_tendsto_of_tendsto
    (((tendsto_const_nhds (x := p x) |>.sub ht).rexp).mono_left hu')
    (hg' x (real_mem hx)).norm (Eventually.of_forall fun n => hl n x hx)
  simpa using hv

end XY.Square.Ray
