module

public import XXZ.Tame

/-!
# Adjoint action in continuous linear maps and the commutator series
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {A B : Op X} {a b : ℝ} {d e : ℕ}

theorem cancel_exp (A : Op X) : exp A * exp (-A) = 1 := by
  rw [← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_right,add_neg_cancel,exp_zero]

theorem cancel_neg (A : Op X) : exp (-A) * exp A = 1 := by
  simpa using cancel_exp (-A)

theorem by_ad (A B : Op X) : exp (Pulse.ad A) B = exp A * B * exp (-A) := by
  let F (z : ℂ) := exp (z • -A) * ((exp (z • ad A)) B) * exp (z • A)
  have hd (z : ℂ) : HasDerivAt F 0 z := by
    have he := (hasDerivAt_exp_smul_const' (Pulse.ad A) z).clm_apply (hasDerivAt_const z B)
    have ht := ((hasDerivAt_exp_smul_const (-A) z).fun_mul he).fun_mul
      (hasDerivAt_exp_smul_const' A z)
    simp only [map_zero,add_zero,mul_apply_eq_comp,ad_apply,adOp] at ht
    convert ht using 1
    noncomm_ring
  have he := is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt)
    (fun z => (hd z).deriv) 1 0
  simp only [F,zero_smul,one_smul,exp_zero,one_mul,mul_one] at he
  rw [zero_smul ℂ (Pulse.ad A), exp_zero,one_apply_eq_self] at he
  nth_rw 2 [← he]
  rw [← mul_assoc,← mul_assoc,cancel_exp,one_mul,
    mul_assoc,cancel_exp,mul_one]

theorem by_ad_sum (A B : Op X) :
    HasSum (fun n : ℕ => ((n.factorial:ℝ)⁻¹) • ((Pulse.ad A)^n) B)
      (exp A * B * exp (-A)) := by
  rw [← by_ad]
  have ht := (ContinuousLinearMap.apply ℂ (Op X) B).hasSum
    (exp_series_hasSum_exp' (𝕂 := ℝ) (Pulse.ad A))
  exact ht

theorem Budget.terms (ha : Budget d a A) (hb : Budget d b B) (n : ℕ) :
    Budget ((n+1)*d) ((4*d*a)^n * (n.factorial:ℝ) * b) (((Pulse.ad A)^n) B) := by
  induction n with
  | zero => simpa using hb
  | succ n ih =>
    rw [pow_succ' (Pulse.ad A),mul_apply_eq_comp,ad_apply]
    refine (ha.ad ih).mono (by rw [add_mul (n+1) 1,one_mul,add_comm]) ?_
    have h := ha.1
    have k := hb.1
    rw [Nat.factorial_succ,pow_succ]
    push_cast
    have hn : 2*((d:ℝ)+(n+1)*d) ≤ 4*d*(n+1) := by nlinarith [(Nat.cast_nonneg (α := ℝ) n)]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn h)
      (by positivity : 0 ≤ (4*d*a)^n * (n.factorial:ℝ) * b)).trans_eq (by ring)

end XY.Square.Pulse
