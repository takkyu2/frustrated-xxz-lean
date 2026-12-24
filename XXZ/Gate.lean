module

public import XXZ.DiskSG

/-!
# Products of local gates with a prescribed first derivative
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Disk

open NormedSpace

section Approximation

variable {A : Type} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
theorem pow_distance {x y : A} {r : ℝ} (hr : 1 ≤ r) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r)
    (n : ℕ) : ‖x^n-y^n‖ ≤ (n:ℝ) * ‖x-y‖ * r^n := by
  have hn := zero_le_one.trans hr
  induction n with
  | zero => simp
  | succ n ih =>
    have he : x^(n+1)-y^(n+1) = (x^n-y^n)*x + y^n*(x-y) := by
      rw [pow_succ,pow_succ,sub_mul,mul_sub]
      abel
    have hp := (norm_pow_le y n).trans (pow_le_pow_left₀ (norm_nonneg _) hy n)
    rw [he]
    refine (norm_add_le _ _).trans (le_trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _)) ?_)
    have hb : r^n ≤ r^(n+1) := by rw [pow_succ]; exact le_mul_of_one_le_right (by positivity) hr
    calc
      _ ≤ ((n:ℝ) * ‖x-y‖ * r^n) * r + r^(n+1) * ‖x-y‖ :=
        add_le_add (mul_le_mul ih hx (norm_nonneg _) (by positivity))
          (mul_le_mul_of_nonneg_right (hp.trans hb) (norm_nonneg _))
      _ = _ := by push_cast; rw [pow_succ]; ring

def dt (n : ℕ) : ℝ := (n:ℝ)⁻¹

theorem dt_pos : Tendsto dt atTop (𝓝[>] 0) :=
  tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop

omit [NormOneClass A] [CompleteSpace A] in
theorem first_order {f : ℝ → A} {x : A} (hf : HasDerivAt f x 0) (h : f 0 = 1) :
    Tendsto (fun n : ℕ => (n:ℝ) • (f (dt n) - 1)) atTop (𝓝 x) := by
  have ht : Tendsto dt atTop (𝓝[≠] (0:ℝ)) :=
    tendsto_nhdsWithin_mono_right (fun _ ha => ne_of_gt ha) dt_pos
  simpa [Function.comp_def,h,dt] using hf.tendsto_slope_zero.comp ht

omit [CompleteSpace A] in
theorem step_norm {f : ℝ → A} {x : A} (hf : HasDerivAt f x 0) (h : f 0 = 1) :
    ∀ᶠ n in atTop, ‖f (dt n)‖ ≤ 1 + (‖x‖ + 1) / (n:ℝ) := by
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (first_order hf h).norm.eventually (gt_mem_nhds (lt_add_one ‖x‖))] with n hn he
  rw [norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _)] at he
  have hu : ‖f (dt n) - 1‖ ≤ (‖x‖+1)/(n:ℝ) := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    exact he.le
  exact (norm_le_norm_sub_add _ 1).trans (by rw [norm_one,add_comm]; gcongr)

theorem product_limit [NormedAlgebra ℚ A] {f : ℝ → A} {x : A} (hf : HasDerivAt f x 0) (h : f 0 = 1) :
    Tendsto (fun n => f (dt n)^n) atTop (𝓝 (exp x)) := by
  let g (s : ℝ) := exp (s • x)
  have hg : HasDerivAt g x 0 := by simpa [g] using hasDerivAt_exp_smul_const x (0:ℝ)
  have h₀ : g 0 = 1 := by simp [g]
  let c := ‖x‖ + 1
  have hc : 0 ≤ c := by unfold c; positivity
  have he : Tendsto (fun n : ℕ => (n:ℝ) * ‖f (dt n)-g (dt n)‖ * Real.exp c) atTop (𝓝 0) := by
    have ht := ((first_order hf h).sub (first_order hg h₀)).norm.mul_const (Real.exp c)
    simpa only [← smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_of_nonneg
      (Nat.cast_nonneg _),sub_self,norm_zero,zero_mul] using ht
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop (0:ℕ),step_norm hf h,step_norm hg h₀] with n hn hp hq
  have hz : g (dt n)^n = exp x := by
    rw [show g (dt n) = exp (dt n • x) from rfl,← exp_nsmul,← Nat.cast_smul_eq_nsmul ℝ,smul_smul,
      dt,mul_inv_cancel₀ (by positivity : (n:ℝ) ≠ 0),one_smul]
  change ‖f (dt n)^n-exp x‖ ≤ _
  rw [← hz]
  exact (pow_distance (le_add_of_nonneg_right (by positivity)) hp hq n).trans
    (mul_le_mul_of_nonneg_left (Real.one_add_div_pow_le_exp
      (show -(n:ℝ) ≤ c from (neg_nonpos.mpr (Nat.cast_nonneg _)).trans hc)) (by positivity))

end Approximation

open scoped Matrix.Norms.Operator

variable {X : Type} [Fintype X] [DecidableEq X]

def Generates (x : Op X) :=
  ∃ f : ℝ → Op X, f 0 = 1 ∧ HasDerivAt f x 0 ∧ ∀ᶠ s in 𝓝[>] 0, Stable (f s)

theorem Generates.exp {x : Op X} (hx : Generates x) : Stable (exp x) := by
  obtain ⟨f,h,hf,hs⟩ := hx
  exact stable_limit ((dt_pos.eventually hs).mono fun n hn => hn.pow n) (product_limit hf h)

theorem Generates.add {x y : Op X} (hx : Generates x) (hy : Generates y) : Generates (x+y) := by
  obtain ⟨f,h,hf,hs⟩ := hx
  obtain ⟨g,j,hg,ht⟩ := hy
  refine ⟨f*g,by simp [h,j],by simpa only [h,j,mul_one,one_mul] using! hf.mul hg,?_⟩
  filter_upwards [hs,ht] with s ha hb using ha.mul hb

omit [DecidableEq X] in
theorem Generates.linear {x : Op X}
    (h : ∀ᶠ s : ℝ in 𝓝[>] 0, Stable (1 + s • x)) : Generates x := by
  refine ⟨fun s => 1 + s • x,by simp,?_,h⟩
  simpa only [one_smul] using! ((hasDerivAt_id' (0:ℝ)).smul_const x).const_add (1:Op X)

omit [DecidableEq X] in
theorem generates_zero : Generates (0 : Op X) := by
  apply Generates.linear
  exact Eventually.of_forall fun s => by simpa using (stable_one (X := X))

theorem Generates.sum {ι : Type} {s : Finset ι} (x : ι → Op X)
    (h : ∀ i ∈ s, Generates (x i)) : Generates (∑ i ∈ s, x i) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact generates_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end XY.Square.Disk
