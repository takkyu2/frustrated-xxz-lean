module

public import XXZ.TangentStep

/-!
# Rules for differentiating a centered time step
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [TopologicalSpace ι] {X : Type} [Fintype X]
  {F H : ι → ℝ → Op X} {G K : ι → Op X}

namespace First

theorem shift {W : ℝ → Op X} {u : ι → ℝ} (h : Differentiable ℝ W)
    (hc : Continuous (deriv W)) (hu : Continuous u) (s : ℝ) :
    First (fun i t => W (u i + s*t)) (fun i => s • deriv W (u i)) := by
  have hd : Continuous (fun p : ι × ℝ => u p.1 + s*p.2) := by fun_prop
  refine ⟨h.continuous.comp hd,fun i t => s • deriv W (u i + s*t),
    (continuous_const (y := s)).smul (hc.comp hd),?_,by simp⟩
  intro i t
  simpa [Function.comp_def] using (h _).hasDerivAt.scomp t
    (((hasDerivAt_id' t).const_mul s).const_add (u i))

theorem scale (h : First F G) : First (fun i t => t • F i t) (fun i => F i 0) := by
  obtain ⟨J,hc,hd,_⟩ := h.der
  refine ⟨continuous_snd.smul h.cont,fun i t => F i t + t • J i t,
    h.cont.add (continuous_snd.smul hc),?_,by simp⟩
  intro i t
  simpa [add_comm] using! (hasDerivAt_id' t).smul (hd i t)

theorem factor (h : First F G) {k : ι → ℝ} (hk : Continuous k) :
    First (fun i t => Real.exp (k i*t) • F i t) (fun i => k i • F i 0 + G i) := by
  obtain ⟨J,hc,hd,he⟩ := h.der
  have hp := ((hk.comp (continuous_fst (Y := ℝ))).mul continuous_snd).rexp
  refine ⟨hp.smul h.cont,
    fun i t => (Real.exp (k i*t)*k i) • F i t + Real.exp (k i*t) • J i t,
    ((hp.mul (hk.comp continuous_fst)).smul h.cont).add (hp.smul hc),?_,by simp [he]⟩
  intro i t
  simpa [add_comm] using! (((hasDerivAt_id' t).const_mul (k i)).exp).smul (hd i t)

theorem flow (h : Continuous G) : First (fun i t => exp (t • G i)) G := by
  have ht : Continuous (fun p : ι × ℝ => exp (p.2 • G p.1)) :=
    (mexp_cont _).comp (continuous_snd.smul (h.comp continuous_fst))
  exact ⟨ht,fun i t => exp (t • G i) * G i,ht.mul (h.comp continuous_fst),
    fun i t => hasDerivAt_exp_smul_const _ _,by simp⟩

end First

theorem real_axis {M : ℂ → Op X} (h : Differentiable ℂ M) :
    Differentiable ℝ (fun t : ℝ => M t) ∧
    Continuous (deriv (fun t : ℝ => M t)) := by
  have hh (t : ℝ) := time_slice (h (t:ℂ)).hasDerivAt
  refine ⟨fun t => (hh t).differentiableAt,?_⟩
  simp only [funext (fun t => (hh t).deriv)]
  exact h.deriv.continuous.comp Complex.continuous_ofReal

theorem rate_smooth {M : ℂ → Op X} (h : Differentiable ℂ M) :
    Differentiable ℝ (rate M) ∧ Continuous (deriv (rate M)) := by
  refine ⟨fun t => (rate_deriv h t).differentiableAt,?_⟩
  rw [funext (fun t => (rate_deriv h t).deriv)]
  have he := h.deriv.continuous.comp Complex.continuous_ofReal
  exact (continuous_const (y := (1/2:ℝ))).smul (he.add he.star)

end XY.Square.Pulse
