module

public import XXZ.SkewZero

/-!
# Finite binary readout with small mean-square error
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Selection

open Switch XY.Square.Dynamic Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

open Real
variable {n : ℕ} {x y : ℝ}

namespace Coins

def prob (x : ℝ) (b : Bool) : ℝ := 1/2 + (if b then x else -x)/4
def sign (b : Bool) : ℝ := if b then 2 else -2

def pm (x : ℝ) (v : Fin n → Bool) := ∏ i, prob x (v i)
def tot (v : Fin n → Bool) := ∑ i, sign (v i)
def out (v : Fin n → Bool) := tot v / n

theorem prob_bounds (hx : |x| ≤ 1) (b) : 1/4 ≤ prob x b ∧ prob x b ≤ 1 := by
  rw [abs_le] at hx
  cases b <;> simp only [prob,Bool.false_eq_true,ite_true,ite_false] <;>
    constructor <;> linarith

theorem pm_nonneg (hx : |x| ≤ 1) (v : Fin n → Bool) : 0 ≤ pm x v :=
  prod_nonneg fun i _ => le_trans (by norm_num) (prob_bounds hx _).1

theorem recur (x : ℝ) (n : ℕ) (F : ℝ → ℝ) :
    ∑ v : Fin (n+1) → Bool, pm x v * F (tot v) =
      ∑ b, prob x b * ∑ v : Fin n → Bool, pm x v * F (sign b + tot v) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro b _
  rw [mul_sum]
  apply sum_congr rfl
  intro v _
  change pm x (Fin.cons b v : Fin (n+1) → Bool) * F (tot (Fin.cons b v)) = _
  rw [pm,tot,Fin.prod_univ_succ,Fin.sum_univ_succ]
  simp [pm,tot,mul_assoc]

theorem pm_sum (x : ℝ) (n) : ∑ v : Fin n → Bool, pm x v = 1 := by
  induction n with
  | zero => simp [pm]
  | succ n ih =>
    have h := recur x n (fun _ => 1)
    simp only [mul_one,ih,Fintype.sum_bool,prob,Bool.false_eq_true,ite_true,ite_false] at h
    rw [h]; ring

theorem pm_first (x : ℝ) (n) : ∑ v : Fin n → Bool, pm x v * tot v = n*x := by
  induction n with
  | zero => simp [tot]
  | succ n ih =>
    rw [recur x n (fun t => t)]
    simp only [mul_add,sum_add_distrib,← sum_mul,ih,pm_sum,Fintype.sum_bool,prob,sign,
      Bool.false_eq_true,ite_true,ite_false]
    push_cast
    ring

theorem pm_second (x : ℝ) (n) :
    ∑ v : Fin n → Bool, pm x v * (tot v)^2 = (n*x)^2 + n*(4-x^2) := by
  induction n with
  | zero => simp [tot]
  | succ n ih =>
    rw [recur x n (fun t => t^2)]
    have hs (b) : ∑ v : Fin n → Bool, pm x v * (sign b + tot v)^2 =
        (sign b)^2 + 2*sign b*(n*x) + ((n*x)^2 + n*(4-x^2)) := by
      simp only [add_sq,mul_add,mul_left_comm (pm x _) (2*sign b),sum_add_distrib,
        ← mul_sum,← sum_mul,pm_sum,pm_first,ih,one_mul]
    simp_rw [hs]
    simp only [Fintype.sum_bool,prob,sign,Bool.false_eq_true,ite_true,ite_false]
    push_cast
    ring

theorem out_first (x : ℝ) (hn : 0 < n) :
    ∑ v : Fin n → Bool, pm x v * out v = x := by
  simp only [out,← mul_div_assoc,← sum_div,pm_first]
  field_simp

theorem out_second (x : ℝ) (hn : 0 < n) :
    ∑ v : Fin n → Bool, pm x v * (out v)^2 ≤ x^2 + 4/n := by
  simp only [out,div_pow,← mul_div_assoc,← sum_div,pm_second]
  field_simp
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (sq_nonneg x)]

end Coins


end XY.Square.Selection
