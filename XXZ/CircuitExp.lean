module

public import XXZ.CircuitAmount

/-!
# Exponential sum bound obtained by summing the trace moments
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls.Circuit

open Matrix Finset NormedSpace
open scoped Matrix.Norms.Operator

variable {I : Type} [Fintype I] [DecidableEq I]

variable {J : Type} [Fintype J] {A : Matrix I I ℂ} {d : J → ℝ} {β : ℝ}

theorem moment_sum (A : Matrix I I ℂ) :
    HasSum (fun n : ℕ => (n.factorial:ℝ)⁻¹ * (A^n).trace.re) (exp A).trace.re := by
  have hf := (traceLinearMap I ℝ ℂ).toContinuousLinearMap.hasSum
    (exp_series_hasSum_exp' (𝕂 := ℝ) A)
  have he := Complex.reCLM.hasSum hf
  change HasSum (fun n : ℕ => (((n.factorial:ℝ)⁻¹) • A^n).trace.re) (exp A).trace.re at he
  simpa only [trace_smul,Complex.smul_re,smul_eq_mul] using he

theorem exp_bound (ha : ∀ n : ℕ, (A^n).trace.re ≤ 2 * ∑ j, d j ^ n)
    (hβ : 0 < β) :
    (exp ((β:ℂ) • A)).trace.re ≤ 2 * ∑ j, Real.exp (β * d j) := by
  have hd (j : J) : HasSum (fun n : ℕ => (n.factorial:ℝ)⁻¹ * (β * d j)^n)
      (Real.exp (β * d j)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact exp_series_hasSum_exp' (𝕂 := ℝ) _
  refine hasSum_le ?_ (moment_sum _) ((hasSum_sum (s := univ) (fun i _ => hd i)).mul_left 2)
  intro n
  rw [smul_pow,trace_smul,← Complex.ofReal_pow,smul_eq_mul,Complex.re_ofReal_mul]
  simp only [mul_pow,← Finset.mul_sum]
  have he := mul_le_mul_of_nonneg_left (ha n) (show 0 ≤ (n.factorial:ℝ)⁻¹ * β^n by positivity)
  linarith

theorem exp_scalar (s : ℂ) : exp (s • (1 : Matrix I I ℂ)) = Complex.exp s • (1 : Matrix I I ℂ) := by
  let f := algebraMap ℂ (Matrix I I ℂ)
  have hc : Continuous f := continuous_algebraMap ℂ (Matrix I I ℂ)
  have he := NormedSpace.map_exp f hc s
  simp only [f,Algebra.algebraMap_eq_smul_one,← Complex.exp_eq_exp_ℂ] at he
  exact he.symm

theorem exp_shift (A : Matrix I I ℂ) (s β : ℝ) :
    (exp ((β:ℂ) • ((s:ℂ) • (1 : Matrix I I ℂ) - A))).trace.re =
      Real.exp (β*s) * (exp (-(β:ℂ) • A)).trace.re := by
  have hc : Commute (((β:ℂ) * s) • (1 : Matrix I I ℂ)) (-(β:ℂ) • A) :=
    (Commute.one_left _).smul_left _
  rw [smul_sub,smul_smul,sub_eq_add_neg,← neg_smul,Matrix.exp_add_of_commute _ _ hc,
    exp_scalar,smul_mul_assoc,one_mul,trace_smul,smul_eq_mul,← Complex.ofReal_mul,
    ← Complex.ofReal_exp,Complex.re_ofReal_mul]

end XY.Square.Walls.Circuit
