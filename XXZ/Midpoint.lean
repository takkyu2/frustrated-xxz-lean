module

public import XXZ.Factors

/-!
# Time-reflected point sampling in a moving frame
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

def frame (Q : ℂ → Op X) (u : ℝ) := exp (Q u)
def back (Q : ℂ → Op X) (u : ℝ) := exp (-Q u)
def sample (Q : ℂ → Op X) (D : Op X) (u t : ℝ) :=
  frame Q (u + (1/2)*t) * exp (t • D) * back Q (u + (-(1/2))*t)

theorem sample_zero (Q : ℂ → Op X) (D : Op X) (u : ℝ) : sample Q D u 0 = 1 := by
  simp [sample,frame,back,cancel_exp]

variable {Q : ℂ → Op X} {u : ι → ℝ}

theorem frame_deriv (hq : Differentiable ℂ Q) (t : ℝ) :
    deriv (frame Q) t = deriv (fun z => exp (Q z)) (t:ℂ) :=
  (time_slice ((((mexp_diff X).comp hq) (t:ℂ)).hasDerivAt)).deriv

theorem sample_first (hq : Differentiable ℂ Q) (hu : Continuous u) (hd : Continuous G) :
    First (fun i => sample Q (G i) (u i))
      (fun i => (deriv (frame Q) (u i) + frame Q (u i) * G i) * back Q (u i)) := by
  obtain ⟨hw,hc⟩ : Differentiable ℝ (frame Q) ∧ Continuous (deriv (frame Q)) :=
    real_axis ((mexp_diff X).comp hq)
  obtain ⟨hv,he⟩ : Differentiable ℝ (back Q) ∧ Continuous (deriv (back Q)) :=
    real_axis ((mexp_diff X).comp hq.neg)
  have hh (t : ℝ) : frame Q t * deriv (back Q) t =
      -(deriv (frame Q) t * back Q t) := by
    have h := (hw t).hasDerivAt.fun_mul (hv t).hasDerivAt
    rw [show (fun t => frame Q t * back Q t) = fun _ => 1 from funext fun _ => cancel_exp _] at h
    exact eq_neg_of_add_eq_zero_right (h.unique (hasDerivAt_const _ _))
  refine (((First.shift hw hc hu (1/2)).mul (First.flow hd)).mul
    (First.shift hv he hu (-(1/2)))).congr fun i => ?_
  simp only [mul_zero,add_zero,zero_smul,exp_zero,mul_one,add_mul,
    Matrix.smul_mul,Matrix.mul_smul,hh]
  module

end XY.Square.Pulse
