module

public import XXZ.Normal

/-!
# Analytic continuation of intensive real support functions through exponential envelopes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ray

open Metric

def right := {z : ℂ | 0 < z.re}
theorem open_right : IsOpen right := isOpen_lt continuous_const Complex.continuous_re
theorem real_mem {x : ℝ} (hx : 0 < x) : (x:ℂ) ∈ right := hx

def Envelope (f : ℝ → ℝ) :=
  ∃ A : ℂ → ℂ, DifferentiableOn ℂ A right ∧
    (∀ z ∈ right, ‖A z‖ ≤ Real.exp (f z.re)) ∧ ∀ x : ℝ, 0 < x → ‖A x‖ = Real.exp (f x)

variable {f g : ℝ → ℝ}

theorem Envelope.analytic (h : Envelope f) : AnalyticOnNhd ℝ f (Set.Ioi 0) := by
  obtain ⟨A,hd,_,he⟩ := h
  intro x hx
  have hu : AnalyticAt ℝ A (x:ℂ) :=
    (hd.analyticOnNhd open_right x (real_mem hx)).restrictScalars
  have hh : AnalyticAt ℝ (fun y : ℝ => A y) x := hu.comp (Complex.ofRealCLM.analyticAt x)
  have hr : AnalyticAt ℝ (fun y : ℝ => (A y).re) x :=
    (Complex.reCLM.analyticAt _).comp hh
  have hi : AnalyticAt ℝ (fun y : ℝ => (A y).im) x :=
    (Complex.imCLM.analyticAt _).comp hh
  have hn : AnalyticAt ℝ (fun y : ℝ => ‖A y‖^2) x := by
    simp only [Complex.sq_norm,Complex.normSq_apply]
    exact (hr.mul hr).add (hi.mul hi)
  have hp : 0 < ‖A (x:ℂ)‖^2 := by rw [he _ hx]; positivity
  have hdv : AnalyticAt ℝ (fun y : ℝ => Real.log (‖A y‖^2) / 2) x := (hn.log hp).div_const
  apply hdv.congr
  filter_upwards [lt_mem_nhds (show 0 < x from hx)] with y hy
  simp [he y hy,Real.log_pow]

theorem Envelope.unique (hf : Envelope f) (hg : Envelope g) (he : f =ᶠ[atTop] g) :
    ∀ x : ℝ, 0 < x → f x = g x := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 he
  let z := max a 0 + 1
  have hz : 0 < z := by unfold z; linarith [le_max_right a 0]
  have hza : a < z := by unfold z; linarith [le_max_left a 0]
  have h0 : f =ᶠ[𝓝 z] g := (lt_mem_nhds hza).mono fun _ h => ha _ (le_of_lt h)
  exact fun x hx => hf.analytic.eqOn_of_preconnected_of_eventuallyEq hg.analytic
    isPreconnected_Ioi (show z ∈ Set.Ioi 0 from hz) h0 hx

theorem affine (a b : ℝ) : Envelope (fun x => x*a+b) := by
  refine ⟨fun z => Complex.exp (z*a+b),by fun_prop,?_,?_⟩
  · intro z _
    simp [Complex.norm_exp]
  intro x _
  simp [Complex.norm_exp]

theorem Envelope.rigid (hf : Envelope f) {a b : ℝ}
    (he : ∀ᶠ x in atTop, f x = x*a+b) : ∀ x, 0 < x → f x = x*a+b :=
  hf.unique (affine _ _) he

end XY.Square.Ray
