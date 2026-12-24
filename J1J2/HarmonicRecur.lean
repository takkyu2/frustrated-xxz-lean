module

public import J1J2.HarmonicBound

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace TorusFee.Harmonic

open Sharp Moment

variable {L : ℕ} {x y u v : ℝ} {d : Cell}

variable {i j n m : ℕ}

def table (n m i j : ℕ) := left n (right m entry) i j

theorem raw (m i j : ℕ) :
    (2*(i:ℝ)+3)*right m entry (i+2) (j+1) - (2*i+1)*right m entry i (j+1) =
    2*(i+1)*right m entry (i+1) j - 2*i*right m entry (i-1) j := by
  induction m using Nat.twoStepInduction generalizing j with
  | zero => exact recur i j
  | one => exact recur i (j+1)
  | more m a b =>
    simp only [right]
    linear_combination 2*b (j+1) - a j

def diff (n m i j : ℕ) := table n m i j - table n m (i+1) (j+1)

theorem diff_step (n m i j : ℕ) :
    diff (n+2) m i j = 2*diff (n+1) m (i+1) j - diff n m i j := by
  simp only [diff,table,left]
  ring

def check (n m i j : ℕ) :=
  4*((n:ℝ)+1)*diff (n+1) m i j + table n m i (j+1)-table (n+2) m i (j+1) -
    2*i*(diff n m (i-1) j - diff (n+2) m (i-1) j)

theorem init (m i j : ℕ) : check 0 m i j = 0 := by
  cases i with
  | zero =>
    norm_num [check,diff,table,left]
    have hu := raw m 0 j
    norm_num at hu
    linarith only [hu]
  | succ i =>
    simp only [check,diff,table,left,Nat.add_sub_cancel,Nat.cast_zero,Nat.cast_succ]
    have hu := raw m (i+1) j
    rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at hu
    linear_combination -2*hu

theorem next (m i j : ℕ) : check 1 m i j = 0 := by
  have h : check 1 m i j = 2*check 0 m (i+1) j := by
    cases i <;> norm_num [check,diff,table,left, Nat.succ_eq_add_one] <;> ring
  rw [h,init,mul_zero]

theorem step_check (n m i j : ℕ) :
    check (n+2) m i j = 2*check (n+1) m (i+1) j - check n m i j := by
  cases i <;> simp only [check,diff_step,table,left,Nat.add_sub_cancel,Nat.cast_zero,Nat.cast_succ] <;> ring

theorem vanishes (n m i j : ℕ) : check n m i j = 0 := by
  induction n using Nat.twoStepInduction generalizing i with
  | zero => exact init m i j
  | one => exact next m i j
  | more n a b => rw [step_check,a,b,mul_zero,sub_zero]

theorem first (n m i j : ℕ) :
    table (n+2) m i j = 2*table (n+1) m (i+1) j - table n m i j := by
  simp only [table,left]

theorem second (n m i j : ℕ) :
    table n (m+2) i j = 2*table n (m+1) i (j+1) - table n m i j := by
  induction n using Nat.twoStepInduction generalizing i with
  | zero => simp only [table,left,right]
  | one => simp only [table,left,right]
  | more n a b =>
    rw [first,first _ (m+1),first _ m,b,a]
    ring

theorem second_one (n i j : ℕ) : table n 1 i j = table n 0 i (j+1) := by
  induction n using Nat.twoStepInduction generalizing i with
  | zero => rfl
  | one => rfl
  | more n a b => rw [first,first _ 0,b,a]

theorem symm_zero (n i j : ℕ) : table n 0 i j = table 0 n j i := by
  induction n using Nat.twoStepInduction generalizing i with
  | zero => exact Moment.symm i j
  | one => exact Moment.symm (i+1) j
  | more n a b => rw [first,second,b,a]

theorem symm_table (n m i j : ℕ) : table n m i j = table m n j i := by
  induction n using Nat.twoStepInduction generalizing i with
  | zero => exact (symm_zero _ _ _).symm
  | one =>
    change table 0 m (i+1) j = _
    rw [second_one,symm_zero]
  | more n a b => rw [first,second,b,a]

theorem symm_coef (n m : ℕ) : coef n m = coef m n := symm_table n m _ _

theorem axis (n : ℕ) :
    (2*(n:ℝ)+3)*coef (n+2) 1+(2*n+1)*coef n 1 = 4*(n+1)*coef (n+1) 0 := by
  have h := vanishes n 0 0 0
  rw [check,diff] at h
  have hu := first n 0 0 1
  change table (n+2) 0 0 1 = 2*table (n+1) 0 1 1 - table n 0 0 1 at hu
  change (2*(n:ℝ)+3)*table (n+2) 1 0 0+(2*n+1)*table n 1 0 0 =
    4*(n+1)*table (n+1) 0 0 0
  rw [second_one,second_one]
  norm_num only [Nat.cast_zero,zero_add,mul_zero,zero_mul,sub_zero] at h
  linear_combination -h + 2*((n:ℝ)+1)*hu

theorem star (n m : ℕ) :
    (2*(n:ℝ)+3)*(coef (n+2) (m+2)+coef (n+2) m)+
    (2*n+1)*(coef n (m+2)+coef n m) = 8*(n+1)*coef (n+1) (m+1) := by
  have h := vanishes n (m+1) 0 0
  rw [check,diff] at h
  norm_num only [Nat.cast_zero,zero_add,mul_zero,zero_mul,sub_zero] at h
  change (2*(n:ℝ)+3)*(table (n+2) (m+2) 0 0 + table (n+2) m 0 0)+
    (2*n+1)*(table n (m+2) 0 0 + table n m 0 0) = 8*(n+1)*table (n+1) (m+1) 0 0
  rw [second,second n m]
  have hu := first n (m+1) 0 1
  norm_num only [zero_add] at hu
  linear_combination -2*h + 4*((n:ℝ)+1)*hu

end TorusFee.Harmonic
end FrustratedXXZ
