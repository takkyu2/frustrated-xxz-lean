module

public import XXZ.Velocity

/-!
# Cauchy estimate in imaginary time for the derivative of the expansion rate
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {A B : Op X} {a b : ℝ} {d e : ℕ}


variable {M D Q E : ℂ → Op X}

theorem herm_bound (A : Op X) : ‖herm A‖ ≤ ‖A‖ := by
  rw [herm,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  have h := norm_add_le A Aᴴ
  rw [l2_opNorm_conjTranspose] at h
  linarith

theorem time_slice {t : ℝ} (h : HasDerivAt M A (t:ℂ)) :
    HasDerivAt (fun x : ℝ => M x) A t := by
  simpa [Function.comp_def] using h.scomp t (Complex.ofRealCLM.hasDerivAt (x := t))

theorem sym_deriv {f : ℝ → Op X} {t : ℝ} (h : HasDerivAt f A t) :
    HasDerivAt (fun x => herm (f x)) (herm A) t :=
  (h.add h.star).const_smul (1/2:ℝ)

def rate (M : ℂ → Op X) (t : ℝ) := herm (M t)

theorem rate_deriv (h : Differentiable ℂ M) (t : ℝ) :
    HasDerivAt (rate M) (herm (deriv M t)) t :=
  sym_deriv (time_slice (h _).hasDerivAt)

theorem rate_bound (he : Differentiable ℂ E)
    (hw : ∀ t, rate M t = A + rate E t) (t : ℝ)
    (hc : ∀ z ∈ Metric.sphere (t:ℂ) 1, ‖E z‖ ≤ a) :
    ‖deriv (rate M) t‖ ≤ a := by
  rw [funext hw,((rate_deriv he t).const_add A).deriv]
  refine (herm_bound _).trans ?_
  simpa using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one he.diffContOnCl hc

def generator (Q D : ℂ → Op X) (z : ℂ) :=
  (deriv (fun t => exp (Q t)) z + exp (Q z) * D z) * exp (-Q z)

theorem generator_eq (hq : Differentiable ℂ Q) (D : ℂ → Op X) (z : ℂ) :
    generator Q D z = moving (Q z) (deriv Q z) (D z) := by
  rw [generator,add_mul,turn_deriv (hq _),moving,turn_sum,adOp,turn_eval]
  abel

theorem generator_diff (hq : Differentiable ℂ Q) (hd : Differentiable ℂ D) :
    Differentiable ℂ (generator Q D) := by
  unfold generator
  exact (Differentiable.add ((mexp_diff X).comp hq).deriv
    (((mexp_diff X).comp hq).mul hd)).mul ((mexp_diff X).comp hq.neg)

end XY.Square.Pulse
