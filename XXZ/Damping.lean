module

public import XXZ.MinorBound

/-!
# A two-level contraction estimate for the matrix exponential
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Disk

open NormedSpace
open scoped Matrix.Norms.Operator

variable {X : Type} [Fintype X] [DecidableEq X]

omit [DecidableEq X] in
theorem scalar_gen (c : ℂ) : Generates (c • (1:Op X)) := by
  apply Generates.linear
  have hc : Continuous (fun s : ℝ => 1+(s:ℂ)*c) := by fun_prop
  filter_upwards [((hc.tendsto 0).mono_left nhdsWithin_le_nhds).eventually
    (eventually_ne_nhds (by simp : (1+((0:ℝ):ℂ)*c) ≠ 0))] with s hs
  simpa only [add_smul,one_smul,mul_smul,Complex.coe_smul] using stable_one.smul hs

def decay (X : Type) [Fintype X] (d : ℝ) : Op X :=
  Matrix.diagonal fun i => -((d:ℂ) * wt i)

omit [DecidableEq X] in
theorem decay_exp (X : Type) [Fintype X] (d s : ℝ) :
    exp (s • decay X d) = damp X (Real.exp (-s*d)) := by
  rw [decay,← Matrix.diagonal_smul,Matrix.exp_diagonal,damp,diag]
  congr 1
  funext i
  rw [Pi.coe_exp,Pi.smul_apply,Complex.real_smul,mono_const,← Complex.ofReal_pow,
    ← Real.exp_nat_mul,Complex.ofReal_exp,Complex.exp_eq_exp_ℂ]
  push_cast
  congr 1
  ring

omit [DecidableEq X] in
theorem lie_product (A B : Op X) :
    Tendsto (fun n => (exp (dt n • A) * exp (dt n • B))^n) atTop (𝓝 (exp (A+B))) := by
  have h (M : Op X) : HasDerivAt (fun s : ℝ => exp (s • M)) M 0 := by
    simpa using! hasDerivAt_exp_smul_const M (0:ℝ)
  exact product_limit (f := fun s : ℝ => exp (s • A) * exp (s • B))
    (by simpa using! (h A).mul (h B)) (by simp)

theorem decay_bound (P Q : Op X) (i j : Config X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Op X), (∀ s : ℝ, 0 ≤ s → Stable (exp (s • A))) →
      ∀ d : ℝ, 0 ≤ d →
        ‖cross P Q i j (exp (A + decay X d))‖ ≤
          Real.exp (-d) * (C * ‖corner (exp (A + decay X d))‖^2) := by
  obtain ⟨C,hc,h⟩ := cross_bound P Q i j
  refine ⟨C,hc,?_⟩
  intro A ha d hd
  have ht := lie_product A (decay X d)
  have hu : Continuous (fun M : Op X => Real.exp (-d) * (C * ‖corner M‖^2)) := by
    unfold corner
    fun_prop
  apply le_of_tendsto_of_tendsto ((continuous_cross P Q i j).norm.continuousAt.tendsto.comp ht)
    (hu.continuousAt.tendsto.comp ht)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have hs : 0 ≤ dt n := by unfold dt; positivity
  have hz : ‖((Real.exp (-dt n*d)):ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) hd
  have he := h _ (ha _ hs) (isUnit_exp _) n _ hz
  rw [Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,← Real.exp_nat_mul,
    show (n:ℝ)*(-dt n*d) = -d by unfold dt; field_simp] at he
  simp only [Function.comp_apply,decay_exp]
  exact he

end XY.Square.Disk
