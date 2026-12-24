module

public import XXZ.SecondTest
public import XY.Characters

/-!
# Longitudinal and transverse test operators and their exact site algebra
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Instrument


open Matrix

variable {X : Type} [Fintype X]

def skewY (i : X) : Op X := ((1/2:ℝ):ℂ) • (ladder i true - ladder i false)

def mode (P : X → Op X) (u : X → ℝ) := ∑ i, (u i:ℂ) • P i

theorem x_adj (i : X) : (spinX i)ᴴ = spinX i := by
  simp [spinX,conjTranspose_smul,ladder_adj,add_comm]

theorem mode_adj {P : X → Op X} (hp : ∀ i, (P i)ᴴ = P i) (u : X → ℝ) :
    (mode P u)ᴴ = mode P u := by
  simp only [mode,conjTranspose_sum,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,hp]

theorem ad_mode (P Q R : X → Op X) [DecidableEq X]
    (h : ∀ i j, adOp (P i) (Q j) = if i = j then R j else 0) (u : X → ℝ) (j : X) :
    adOp (mode P u) (Q j) = (u j:ℂ) • R j := by
  rw [ad_swap,mode,ad_sum]
  simp only [ad_smul,fun i => ad_swap (Q j) (P i),h,smul_neg,smul_ite,smul_zero,
    ← Finset.sum_neg_distrib,neg_neg,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

theorem ad_mode_z (u : X → ℝ) (j : X) (b : Bool) :
    adOp (mode spinZ u) (ladder j b) =
      (u j:ℂ) • ((if b then (1:ℂ) else -1) • ladder j b) := by
  apply ad_mode spinZ (fun i => ladder i b)
    (fun i => (if b then (1:ℂ) else -1) • ladder i b)
  intro i k
  rw [spinZ,sub_ad,ad_number,smul_ad,show adOp (1:Op X) (ladder k b) = 0 by
    simp [adOp],smul_zero,sub_zero]
  split <;> simp_all

theorem ad_mode_hop (u : X → ℝ) (i j : X) :
    adOp (mode spinZ u) (hop i j) = ((u i:ℂ)-u j) • hop i j := by
  rw [hop,ad_product,ad_mode_z,ad_mode_z]
  simp only [ite_true,Bool.false_eq_true,ite_false,one_smul,neg_one_smul,Matrix.smul_mul,
    Matrix.mul_smul,Matrix.mul_neg,smul_neg,sub_smul,← sub_eq_add_neg]

theorem ad_xz [DecidableEq X] (i j : X) :
    adOp (spinX i) (spinZ j) = if i = j then -skewY j else 0 := by
  rw [ad_swap,spinZ,sub_ad,smul_ad,
    show adOp (1 : Op X) (spinX i) = 0 by simp [adOp],smul_zero,sub_zero,
    spinX,ad_smul,ad_linear,ad_number,ad_number]
  by_cases h : i = j
  · subst j; simp [skewY,sub_eq_add_neg]
  simp [Ne.symm h,h]

theorem ad_xy [DecidableEq X] (i j : X) :
    adOp (spinX i) (skewY j) = if i = j then -spinZ j else 0 := by
  rw [spinX,skewY,smul_ad,ad_smul,linear_ad,ad_sub,ad_sub,
    ad_equal_ladder,ad_equal_ladder,ad_swap (ladder i true) (ladder j false),
    ad_ladder,ad_ladder]
  by_cases h : i = j
  · subst j
    simp only [ite_true,pauliZ,spinZ,two_smul]
    push_cast
    module
  simp [h,Ne.symm h]

theorem ad_xx (i j : X) : adOp (spinX i) (spinX j) = 0 := by
  by_cases h : i = j
  · simp [h,adOp]
  simp only [spinX,smul_ad,ad_smul,linear_ad,ad_linear]
  simp only [adOp,fun b c => ladder_commute h b c,
    sub_self,add_zero,smul_zero]

theorem ad_mode_xz (u : X → ℝ) (j : X) :
    adOp (mode spinX u) (spinZ j) = -(u j : ℂ) • skewY j := by
  simpa only [smul_neg,neg_smul] using
    ad_mode spinX spinZ (fun i => -skewY i) ad_xz u j

theorem ad_mode_xy (u : X → ℝ) (j : X) :
    adOp (mode spinX u) (skewY j) = -(u j : ℂ) • spinZ j := by
  simpa only [smul_neg,neg_smul] using
    ad_mode spinX skewY (fun i => -spinZ i) ad_xy u j

theorem ad_mode_xx (u : X → ℝ) (j : X) :
    adOp (mode spinX u) (spinX j) = 0 := by
  simpa using ad_mode spinX spinX (fun _ => 0) (by simp [ad_xx]) u j

end XY.Square.Instrument
