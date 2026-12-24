module

public import XXZ.Macroscopic

/-!
# Uniform local budgets and derivatives of finite sums of time profiles
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

abbrev Signal := ℂ → BulkOp

variable {A B U V U' V' : Signal} {G T : BulkOp}

def Managed (A : Signal) := ∀ R : ℝ, ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧
  ∀ r : ℂ, ‖r‖ ≤ R → ∀ L, Budget d C (A r L)

namespace Managed

theorem later (h : Managed A) (R : ℝ) :
    ∀ᶠ p : ℕ × ℝ in atTop, ∀ r : ℂ, ‖r‖ ≤ R → ∀ L, Budget p.1 p.2 (A r L) := by
  obtain ⟨d,C,_,h⟩ := h R
  filter_upwards [eventually_ge_atTop (d,C)] with p hp r hr L
  exact (h r hr L).mono hp.1 hp.2

theorem pulse (h : LocalSum G) {f : ℂ → ℂ} (hc : Continuous f) :
    Managed (fun t => f t • G) := by
  obtain ⟨d,C,h⟩ := h
  intro R
  obtain ⟨a,ha⟩ := (isCompact_closedBall (0:ℂ) R).bddAbove_image hc.norm.continuousOn
  have hn := (h 0).1
  refine ⟨d,|a| * C,by positivity,?_⟩
  intro r hr L
  have hh : ‖f r‖ ≤ a := ha (Set.mem_image_of_mem _ (by simpa using hr :
    r ∈ Metric.closedBall (0:ℂ) R))
  exact ((h L).scale (f r)).mono le_rfl (mul_le_mul_of_nonneg_right
    (hh.trans (le_abs_self _)) hn)

theorem const (h : LocalSum G) : Managed (fun _ => G) := by
  obtain ⟨d,C,h⟩ := h
  exact fun _ => ⟨d,C,(h 0).1,fun _ _ => h⟩

theorem add (ha : Managed A) (hb : Managed B) : Managed (fun t => A t+B t) := by
  intro R
  obtain ⟨d,C,hc,h⟩ := ha R
  obtain ⟨e,D,hd,k⟩ := hb R
  exact ⟨max d e,C+D,by positivity,fun r hr L => (h r hr L).plus (k r hr L)⟩

theorem sum {ι : Type} {f : ι → Signal} (s : Finset ι) (h : ∀ i ∈ s, Managed (f i)) :
    Managed (fun t => ∑ i ∈ s, f i t) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const LocalSum.zero
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h _ (mem_insert_self _ _)).add (ih fun _ hj => h _ (mem_insert_of_mem hj))

end Managed

structure Mode (A B : Signal) : Prop where
  first : Managed A
  second : Managed B
  der : ∀ L t, HasDerivAt (fun z => A z L) (B t L) t

namespace Mode

theorem single {f g : ℂ → ℂ} (h : LocalSum G) (hd : ∀ t, HasDerivAt f (g t) t) :
    Mode (fun t => f t • G) (fun t => g t • G) := by
  have hh : Differentiable ℂ f := fun t => (hd t).differentiableAt
  have hg : Continuous g := by rw [← funext fun t => (hd t).deriv]; exact hh.deriv.continuous
  exact ⟨Managed.pulse h hh.continuous,Managed.pulse h hg,fun L t => (hd t).smul_const (G L)⟩

theorem add (ha : Mode A U) (hb : Mode B V) :
    Mode (fun t => A t+B t) (fun t => U t+V t) :=
  ⟨ha.first.add hb.first,ha.second.add hb.second,fun L t => (ha.der L t).add (hb.der L t)⟩

theorem sum {ι : Type} {f g : ι → Signal} (s : Finset ι)
    (h : ∀ i ∈ s, Mode (f i) (g i)) : Mode (fun t => ∑ i ∈ s, f i t) (fun t => ∑ i ∈ s, g i t) := by
  refine ⟨Managed.sum _ (fun i hi => (h i hi).first),Managed.sum _ (fun i hi => (h i hi).second),?_⟩
  intro L t
  simp only [Finset.sum_apply]
  exact HasDerivAt.fun_sum fun i hi => (h i hi).der L t

theorem diff (h : Mode A B) (L) : Differentiable ℂ (fun z => A z L) :=
  fun t => (h.der L t).differentiableAt

end Mode

end XY.Square.Pulse
