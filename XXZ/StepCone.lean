module

public import XXZ.OrderLimits

/-!
# Monotone limits of cones of tests on the minimizing set
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Iso

variable {t K μ a b c v x C : ℝ} {ω η ξ : State}
  {V U : State → ℝ} {F : ℕ → State → ℝ}
  {A B : Spot} {d : Bool} {i j k : Cell}

abbrev Family := (State → ℝ) → Prop

structure Conic (H : Family) : Prop where
  plus : ∀ {V U}, H V → H U → H (fun ω => V ω + U ω)
  scale : ∀ {V a}, H V → 0 ≤ a → H (fun ω => a * V ω)

def Closure (t K μ : ℝ) (d : Bool) (H : Family) (V : State → ℝ) :=
  Bounded t K μ V ∧ ∃ F : ℕ → State → ℝ, (∀ n, H (F n)) ∧
    (∀ ω, Minimizes t K μ ω → ∀ i j : ℕ, (if d then i ≤ j else j ≤ i) → F i ω ≤ F j ω) ∧
    ∀ ω, Minimizes t K μ ω → Tendsto (fun n => F n ω) atTop (𝓝 (V ω))

variable {H : Family}

theorem Conic.close (h : Conic H) (t K μ : ℝ) (d : Bool) : Conic (Closure t K μ d H) := by
  constructor
  · rintro V U ⟨hv,F,hf,hm,hl⟩ ⟨hu,G,hg,hn,hr⟩
    exact ⟨hv.add hu,fun n ω => F n ω+G n ω,fun n => h.plus (hf n) (hg n),
      fun ω hω i j hij => add_le_add (hm _ hω i j hij) (hn _ hω i j hij),
      fun ω hω => (hl _ hω).add (hr _ hω)⟩
  rintro V a ⟨hv,F,hf,hm,hl⟩ ha
  exact ⟨hv.scale a,fun n ω => a * F n ω,fun n => h.scale (hf n) ha,
    fun ω hω i j hij => mul_le_mul_of_nonneg_left (hm _ hω i j hij) ha,
    fun ω hω => (hl _ hω).const_mul _⟩

theorem Closure.equal (h : Closure t K μ d H V)
    (he : ∀ ω, Minimizes t K μ ω → V ω = U ω) : Closure t K μ d H U := by
  obtain ⟨hv,F,hf,hm,hl⟩ := h
  exact ⟨hv.equal he,F,hf,hm,fun ω hw => by rw [← he _ hw]; exact hl _ hw⟩

theorem Closure.base (h : H V) (hv : Bounded t K μ V) : Closure t K μ d H V :=
  ⟨hv,fun _ => V,fun _ => h,fun _ _ _ _ _ => le_rfl,fun _ _ => tendsto_const_nhds⟩

theorem Closure.falls (h : Closure t K μ false H V)
    (hc : ∀ U, H U → ContinuousOn U {ω | Minimizes t K μ ω})
    (he : ∀ U, H U → Ray.Envelope (score t K μ U)) :
    Ray.Envelope (score t K μ V) := by
  obtain ⟨hv,F,hf,hm,hl⟩ := h
  exact falling (fun n => he _ (hf n)) hv (fun n => hc _ (hf n))
    (fun ω hw i j hij => hm ω hw j i hij) hl

theorem Closure.rises (h : Closure t K μ true H V)
    (hc : ∀ U, H U → Bounded t K μ U)
    (he : ∀ U, H U → Ray.Envelope (score t K μ U)) :
    Ray.Envelope (score t K μ V) := by
  obtain ⟨hv,F,hf,hm,hl⟩ := h
  exact rising (fun n => he _ (hf n)) hv (fun n => hc _ (hf n))
    (fun ω hw i j hij => hm ω hw i j hij) hl

theorem inside (ht : 0 < t) (hk : K ≤ 2*t) (hl : -2*t < K) (a : ℝ) :
    Stays t K a (2*a) := by
  have hf : Continuous (fun s : ℝ => t+s^2*a) := by fun_prop
  have hg : Continuous (fun s : ℝ => K+s^2*(2*a)+2*(t+s^2*a)) := by fun_prop
  apply Eventually.filter_mono nhdsWithin_le_nhds
  have hh := hf.continuousAt (x := 0) |>.eventually (lt_mem_nhds (by simpa))
  have h' := hg.continuousAt (x := 0) |>.eventually (lt_mem_nhds
    (show 0 < K+(0:ℝ)^2*(2*a)+2*(t+(0:ℝ)^2*a) by linarith))
  filter_upwards [hh,h'] with s hs hf
  exact ⟨le_of_lt hs,abs_le.mpr ⟨by change 0 < K+s^2*(2*a)+2*(t+s^2*a) at hf; linarith,
    by linarith⟩⟩

end Iso

end XY.Square.Pulse
