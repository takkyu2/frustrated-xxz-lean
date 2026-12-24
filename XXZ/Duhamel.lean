module

public import XXZ.Tight

/-!
# Differentiation of a time-dependent change of basis without commuting its derivatives
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {A B : Op X} {a b : ℝ} {d e : ℕ}

open intervalIntegral

@[fun_prop] theorem mexp_diff (X : Type) [Fintype X] :
    Differentiable ℂ (exp : Op X → Op X) := fun _ => (exp_analytic _).differentiableAt

@[fun_prop] theorem mexp_cont (X : Type) [Fintype X] :
    Continuous (exp : Op X → Op X) := (mexp_diff X).continuous

def arc (A B C : Op X) (u : ℝ) := exp (u • A) * B * exp (u • -C)

def turn (A B C : Op X) := ∫ u in (0:ℝ)..1, arc A B C u

theorem continuous_arc (A B C : Op X) : Continuous (arc A B C) := by unfold arc; fun_prop

theorem continuous_turn (X : Type) [Fintype X] :
    Continuous (fun p : Op X × Op X × Op X => turn p.1 p.2.1 p.2.2) := by
  apply continuous_parametric_intervalIntegral_of_continuous
    (f := fun p : Op X × Op X × Op X => arc p.1 p.2.1 p.2.2) _ continuous_const
  unfold Function.uncurry arc
  fun_prop

theorem arc_deriv (A B C : Op X) (u : ℝ) :
    HasDerivAt (arc A B C) (arc A (A*B - B*C) C u) u := by
  have h := ((hasDerivAt_exp_smul_const A u).mul_const B).fun_mul
    (hasDerivAt_exp_smul_const' (-C) u)
  unfold arc
  simpa only [sub_eq_add_neg,neg_mul,mul_neg,mul_add,add_mul,mul_assoc] using! h

theorem turn_eval (A B C : Op X) : turn A (A*B-B*C) C = exp A * B * exp (-C) - B := by
  have h := integral_eq_sub_of_hasDerivAt (fun u _ => arc_deriv A B C u)
    ((continuous_arc _ _ _).intervalIntegrable (0:ℝ) 1)
  simpa only [arc,one_smul,zero_smul,exp_zero,one_mul,mul_one] using! h

theorem turn_delta (A B : Op X) : turn A (A-B) B = (exp A - exp B) * exp (-B) := by
  have h := turn_eval A 1 B
  simpa only [mul_one,one_mul,sub_mul,cancel_exp] using h

theorem turn_sum (A B C D : Op X) :
    turn A (B+C) D = turn A B D + turn A C D := by
  have h := integral_add (μ := MeasureTheory.volume)
    ((continuous_arc A B D).intervalIntegrable (0:ℝ) 1)
    ((continuous_arc A C D).intervalIntegrable (0:ℝ) 1)
  simpa only [turn,arc,add_mul,mul_add] using h

theorem turn_scale (z : ℂ) (A B C : Op X) : turn A (z • B) C = z • turn A B C := by
  simp only [turn,arc,Matrix.mul_smul,Matrix.smul_mul,integral_smul]

theorem turn_deriv {Q : ℂ → Op X} {z : ℂ} (h : DifferentiableAt ℂ Q z) :
    deriv (fun t => exp (Q t)) z * exp (-(Q z)) = turn (Q z) (deriv Q z) (Q z) := by
  have he : DifferentiableAt ℂ (fun t => exp (Q t)) z :=
    (exp_analytic _).differentiableAt.comp z h
  have ht := (hasDerivAt_iff_tendsto_slope.mp he.hasDerivAt).mul_const (exp (-(Q z)))
  have hu := (continuous_turn X).continuousAt.tendsto.comp
    ((h.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ))).prodMk_nhds
      ((hasDerivAt_iff_tendsto_slope.mp h.hasDerivAt).prodMk_nhds (tendsto_const_nhds (x := Q z))))
  refine tendsto_nhds_unique ht (hu.congr' ?_)
  filter_upwards with t
  simp only [Function.comp_apply,slope,vsub_eq_sub,turn_scale,turn_delta,Matrix.smul_mul]

end XY.Square.Pulse
