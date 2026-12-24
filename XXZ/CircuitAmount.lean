module

public import XXZ.CircuitPath

/-!
# A trace bound from absolute row sums by arithmetic and geometric means
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls.Circuit

open Matrix Finset NormedSpace
open scoped Matrix.Norms.Operator

variable {I : Type} [Fintype I] [DecidableEq I]

variable {A : Matrix I I ℂ} {P : Matrix I I ℝ} {d : I → ℝ}

theorem product_bound {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) (hx : ∀ k, 0 ≤ x k) :
    (n:ℝ) * ∏ k, x k ≤ ∑ k, x k ^ n := by
  have ht : 0 < (n:ℝ) := by positivity
  have hp := Real.geom_mean_le_arith_mean univ (fun _ : Fin n => 1) (fun i => x i ^ n)
    (by simp) (by simpa using ht) (fun i _ => pow_nonneg (hx i) _)
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,Real.rpow_one,one_mul,
    prod_pow,Real.pow_rpow_inv_natCast (prod_nonneg (fun i _ => hx i)) hn.ne'] at hp
  rw [mul_comm]
  exact (le_div_iff₀ ht).mp hp

omit [Fintype I] in
theorem positive (hp : ∀ i j, 0 ≤ P i j) (n : ℕ) (i j : I) (w : Fin n → I) :
    0 ≤ path P n i j w := by
  induction n generalizing i with
  | zero => simp [path]; split <;> norm_num
  | succ n ih => exact mul_nonneg (hp _ _) (ih _ _)

omit [Fintype I] in
theorem split (ha : ∀ i j, ‖A i j‖ = d i * P i j) (n : ℕ) (i j : I) (w : Fin n → I) :
    ‖path A n i j w‖ = (∏ k, d (label i w k)) * path P n i j w := by
  induction n generalizing i with
  | zero => by_cases h : i = j <;> simp [path,h]
  | succ n ih =>
    rw [path,path,norm_mul,ha,ih,Fin.prod_univ_succ]
    simp only [label,Fin.castSucc_zero,Fin.cons_zero,Fin.castSucc_succ,Fin.cons_succ]
    have he (k : Fin n) : Fin.cons (α := fun _ => I) (w 0) (Fin.tail w) k.castSucc =
        w k.castSucc := by rw [Fin.cons_self_tail]
    simp only [he]
    ring

theorem compared (ha : ∀ i j, ‖A i j‖ = d i * P i j)
    (hd : ∀ i, 0 ≤ d i) (hp : ∀ i j, 0 ≤ P i j) {n : ℕ} (hn : 0 < n) :
    ‖(A^n).trace‖ ≤ (diagonal (fun i => d i ^ n) * P^n).trace := by
  let u := fun i => d i ^ n
  have he := traced u P n 0
  rw [pow_zero,mul_one,add_zero] at he
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
  rw [← he]
  unfold Matrix.trace
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro i _
  rw [diag_apply,diag_apply,← expand A]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans ?_
  rw [Finset.mul_sum,tally,of_apply]
  apply sum_le_sum
  intro w _
  rw [split ha,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (product_bound hn _ (fun k => hd _)) (positive hp _ _ _ _)

theorem row_trace (hd : ∀ i, 0 < d i) (ha : ∀ i, ∑ j, ‖A i j‖ ≤ d i) (n : ℕ) :
    ‖(A^n).trace‖ ≤ ∑ i, d i ^ n := by
  cases isEmpty_or_nonempty I with
  | inl h => simp [Matrix.trace]
  | inr h =>
    by_cases hn : n = 0
    · simp [hn,Matrix.trace]
    let P := Matrix.of fun i j => ‖A i j‖ / d i
    have hp (i j) : 0 ≤ P i j := div_nonneg (norm_nonneg _) (hd i).le
    have he (i j) : ‖A i j‖ = d i * P i j := by
      exact (mul_div_cancel₀ _ (hd i).ne').symm
    have hu : ‖P‖ ≤ 1 := by
      rw [linfty_opNorm_def,← NNReal.coe_one,NNReal.coe_le_coe,Finset.sup_le_iff]
      intro i _
      rw [← NNReal.coe_le_coe,NNReal.coe_sum,NNReal.coe_one]
      simp only [coe_nnNorm,Real.norm_of_nonneg (hp i _)]
      simp only [P,of_apply,← sum_div]
      exact (div_le_one (hd i)).mpr (ha i)
    refine (compared he (fun i => (hd i).le) hp (Nat.pos_of_ne_zero hn)).trans ?_
    unfold Matrix.trace
    apply sum_le_sum
    intro i _
    rw [diag_apply,diagonal_mul]
    have hb := (Real.le_norm_self _).trans ((norm_apply_le_linfty_opNorm (P^n) i i).trans
      ((norm_pow_le P n).trans (pow_le_one₀ (norm_nonneg _) hu)))
    exact mul_le_of_le_one_right (pow_nonneg (hd i).le _) hb

end XY.Square.Walls.Circuit
