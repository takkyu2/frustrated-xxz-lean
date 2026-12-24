module

public import XXZ.CuspPositive

/-!
# Real nonnegative imaginary-time word tables for positive sources
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Cusp

open Finset Matrix NormedSpace Selection Pulse.Iso
open scoped ComplexOrder Matrix.Norms.Operator

variable {t K μ h β E : ℝ} {L : ℕ} {η : State}
  {q : Box t K μ} {s : Series t K μ η} {X : Type} [Fintype X]
  {A B : Op X} {i j k : Cell} {d b : Bool}

theorem semigroup (ha : Bright A) (hp : 0 ≤ β) : Bright (exp ((β:ℂ) • A)) := by
  let f (v : ℝ) := (1:Op X) + v • ((β:ℂ) • A)
  have hd : HasDerivAt f ((β:ℂ) • A) 0 := by
    simpa only [one_smul] using!
      ((hasDerivAt_id' (0:ℝ)).smul_const ((β:ℂ) • A)).const_add (1:Op X)
  intro σ τ
  have he := (show Continuous (fun M : Op X => M σ τ) from
    continuous_apply_apply _ _).continuousAt.tendsto.comp
    (Disk.product_limit hd (show f 0 = 1 by simp [f]))
  refine ge_of_tendsto' he fun n => ?_
  have h : Bright (f (Disk.dt n)) := by
    intro i j
    simp only [f,Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply,Complex.real_smul,smul_eq_mul]
    exact add_nonneg (by split <;> simp) (mul_nonneg (Facet.ofReal_nn (by unfold Disk.dt; positivity))
      (mul_nonneg (Facet.ofReal_nn hp) (ha i j)))
  exact h.pow n σ τ

theorem kernel {q : Box t K (2*K)} (hq : PureField q) (ht : 0 < t)
    (hk : 2*t ≤ K) (hp : 0 ≤ β) : Bright (Upper.kernel q.H β) := by
  obtain ⟨E,he,_⟩ := hq
  let A := fieldOp t K (2*K) q.h q.L
  have hc : Commute ((β:ℂ) • (-A)) (((β:ℂ) * E) • (1 : Op (Site q.L))) :=
    (Commute.one_right _).smul_right _
  have hu : Upper.kernel q.H β = Real.exp (β*E) • exp ((β:ℂ) • (-A)) := by
    rw [he,Upper.kernel,gapOp,neg_smul,← smul_neg,neg_sub,sub_eq_add_neg,add_comm ((E:ℂ) • (1 : Op (Site q.L))),smul_add,
      smul_smul,Matrix.exp_add_of_commute _ _ hc,Walls.Circuit.exp_scalar,Matrix.mul_smul,mul_one,
      ← Complex.ofReal_mul,← Complex.ofReal_exp,Complex.coe_smul]
  intro σ τ
  rw [hu,Matrix.smul_apply,Complex.real_smul]
  exact mul_nonneg (Facet.ofReal_nn (Real.exp_pos _).le) (semigroup (center ht hk q.field.le) hp σ τ)

theorem pair_nn {q : Box t K (2*K)} (hq : PureField q) (ht : 0 < t)
    (hk : 2*t ≤ K) (hp : 0 ≤ β) (u v : Word Cell) :
    0 ≤ Time.pair q u β v :=
  value q (compose (compose (words _) (kernel hq ht hk hp)) (words _))

end XY.Square.Cusp
