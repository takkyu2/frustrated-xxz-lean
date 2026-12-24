module

public import XXZ.FiniteTest

/-!
# A bounded auxiliary field and equality of competing slopes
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

def turn (z : ℂ) := (z-1)/(z+1)
def turnR (x : ℝ) := (x-1)/(x+1)

theorem turn_real (x : ℝ) : turn (x:ℂ) = ↑(turnR x) := by simp [turn,turnR]

theorem den {z : ℂ} (hz : z ∈ right) : z+1 ≠ 0 := by
  intro he
  have hh := congrArg Complex.re he
  simp at hh
  change 0 < z.re at hz
  linarith

theorem turn_diff : DifferentiableOn ℂ turn right :=
  (differentiableOn_id.sub_const _).div (differentiableOn_id.add_const _) (fun _ => den)

theorem turn_small {z : ℂ} (hz : z ∈ right) : ‖turn z‖ ≤ 1 := by
  rw [turn,norm_div,div_le_one (norm_pos_iff.mpr (den hz))]
  have h : ‖z-1‖^2 ≤ ‖z+1‖^2 := by
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_sub,Complex.normSq_add]
    change 0 < z.re at hz
    simp
    linarith
  nlinarith [norm_nonneg (z+1)]

theorem turn_bound {x : ℝ} (hx : 0 < x) : ‖turnR x‖ ≤ 1 := by
  simpa [turn_real] using turn_small (real_mem hx)

theorem turn_deriv : HasDerivAt turnR (1/2) 1 := by
  convert ((hasDerivAt_id' (1:ℝ)).sub_const 1).div
    ((hasDerivAt_id' 1).add_const 1) (by norm_num) using 1
  · rfl
  norm_num

def Match (c D a b ε : ℝ) (S : Finset ℝ) :=
  ∃ F : ℂ → ℂ, DifferentiableOn ℂ F right ∧
    (∀ z ∈ right, ‖F z‖ ≤ Real.exp (D + ε)) ∧ ‖F 1‖ ≤ Real.exp (c + ε) ∧
    ∀ x ∈ S, 0 < x → ∀ d ∈ ({a,b} : Set ℝ), Real.exp (c + turnR x*d - ε) ≤ ‖F x‖

theorem slope_deriv {F : ℂ → ℂ} (hf : DifferentiableOn ℂ F right)
    (hc : ‖F 1‖ ≤ Real.exp c)
    (hh : ∀ x : ℝ, 0 < x → Real.exp (c + turnR x*a) ≤ ‖F x‖) :
    deriv (fun x : ℝ => Real.log ‖F x‖) 1 = (1/2)*a := by
  have h₁ : ‖F 1‖ = Real.exp c := hc.antisymm (by simpa [turnR] using hh 1 one_pos)
  have h₀ : F ((1:ℝ):ℂ) ≠ 0 := norm_pos_iff.mp (by simpa [h₁] using Real.exp_pos c)
  have hd : DifferentiableAt ℝ (fun x : ℝ => F x) 1 :=
    ((hf.analyticOnNhd open_right _ (real_mem one_pos)).restrictScalars.comp
      (Complex.ofRealCLM.analyticAt (1:ℝ))).differentiableAt
  have he := ((hd.norm ℂ h₀).log (norm_ne_zero_iff.mpr h₀)).hasDerivAt
  have hx : IsLocalMin (fun x : ℝ => Real.log ‖F x‖ - (c + turnR x*a)) 1 := by
    filter_upwards [lt_mem_nhds (zero_lt_one' ℝ)] with x hx
    simp only [Complex.ofReal_one,h₁,Real.log_exp,show turnR 1 = 0 by norm_num [turnR],
      zero_mul,add_zero,sub_self,sub_nonneg]
    exact (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le (hh x hx))).mpr (hh x hx)
  exact sub_eq_zero.mp (hx.hasDerivAt_eq_zero (he.sub ((turn_deriv.mul_const a).const_add c)))

theorem equal (h : ∀ ε > 0, ∀ S : Finset ℝ, Match c D a b ε S) : a = b := by
  let I := ℕ × Finset ℝ
  let e (i : I) := ((i.1:ℝ)+1)⁻¹
  have hn : Tendsto (fun i : I => i.1) atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop ((n,∅):I)] with i hi
    exact hi.1
  have he : Tendsto e atTop (𝓝 0) := by
    exact (tendsto_atTop_mono (f := fun i : I => (i.1:ℝ)) (g := fun i : I => (i.1:ℝ)+1)
      (fun _ => le_add_of_nonneg_right zero_le_one) (tendsto_natCast_atTop_atTop.comp hn)).inv_tendsto_atTop
  have hh (i : I) := h (e i) (by unfold e; positivity) i.2
  unfold Match at hh
  choose F hd hb hc ht using hh
  have hu : BoundedNear atTop F right := by
    apply bounded_of_exp
    intro R _
    refine ⟨D+1,?_⟩
    filter_upwards [he.eventually (gt_mem_nhds zero_lt_one)] with i hi z hz _
    exact (hb i z hz).trans (Real.exp_le_exp.mpr (by linarith))
  obtain ⟨u,G,hf,hg,hG⟩ := normal open_right hu (Eventually.of_forall hd)
  have hc' : ‖G 1‖ ≤ Real.exp c := by
    have hp := (he.const_add c).rexp
    rw [add_zero] at hp
    exact le_of_tendsto_of_tendsto (hG _ (by simp [right]) |>.norm)
      (hp.mono_left hf) (Eventually.of_forall hc)
  have hl (d) (hd' : d ∈ ({a,b} : Set ℝ)) (x : ℝ) (hx : 0 < x) :
      Real.exp (c + turnR x*d) ≤ ‖G x‖ := by
    have hp := (tendsto_const_nhds (x := c+turnR x*d) |>.sub he).rexp
    rw [sub_zero] at hp
    refine le_of_tendsto_of_tendsto (hp.mono_left hf) (hG x (real_mem hx) |>.norm) ?_
    filter_upwards [(eventually_ge_atTop ((0,{x}):I)).filter_mono hf] with i hi
    exact ht i x (hi.2 (mem_singleton_self _)) hx _ hd'
  linarith only [slope_deriv hg hc' (hl a (by simp)),slope_deriv hg hc' (hl b (by simp))]

end Port

end XY.Square.Pulse
