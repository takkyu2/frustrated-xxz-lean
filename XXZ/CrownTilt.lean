module

public import XXZ.CrownEvent

/-!
# Product domination for marked slots with arbitrary exterior tests
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Crown

open Walls Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator

variable {t K h β a c C ρ : ℝ} {L R : ℕ}

variable {σ τ : Config (Site L)} {e : Edge L}


variable {n : ℕ} [NeZero n] {u v : Story L n} {i j : Fin n}

variable {δ : ℝ} {F : Story L n → ℝ}

def addCost (t K δ : ℝ) (z : Letter L → ℝ) :=
  ∑ m, 2*(δ*rate t K m)*z (some m)

def Away (F : Story L n → ℝ) (i : Fin n) : Prop :=
  ∀ (u : Story L n) (m : Record L), u i = none → F (change u i (some m)) = F u

omit [NeZero n] in
theorem away_mul {s : Finset (Fin n)} {z : Fin n → Letter L → ℝ}
    (hf : Away F i) (hi : i ∉ s) :
    Away (fun u => F u * ∏ j ∈ s, z j (u j)) i := by
  intro u m hu
  dsimp only
  rw [hf u m hu]
  congr 1
  refine prod_congr rfl fun j hj => ?_
  rw [change_other (show j ≠ i by rintro rfl; contradiction)]

variable (ht : 0 < t) (hk : 2*t < K) (hd : 0 < δ)
include ht hk hd

omit [NeZero n] in
theorem cost_nn (z : Letter L → ℝ) (hz : ∀ l, 0 ≤ z l) : 0 ≤ addCost t K δ z :=
  sum_nonneg fun m _ => mul_nonneg (mul_nonneg (by norm_num)
    (mul_pos hd (rate_pos ht hk m)).le) (hz _)

theorem single_tilt (hf : ∀ u, 0 ≤ F u) (hi : Away F i)
    (z : Letter L → ℝ) (h₀ : z none = 0) (hz : ∀ l, 0 ≤ z l) :
    total t K δ (fun u => F u * (1 + z (u i))) ≤
      total t K δ F * Real.exp (addCost t K δ z) := by
  simp_rw [mul_add,mul_one]
  rw [total_add,total_pay,h₀,mul_zero,zero_add]
  refine le_trans (b := total t K δ F * (addCost t K δ z + 1)) ?_
    (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (total_nn ht hk hd hf))
  rw [mul_add,mul_one,add_comm,add_le_add_iff_right,addCost,Finset.mul_sum]
  refine sum_le_sum fun m _ => ?_
  have hs := pay_cap ht hk hd hf m (fun u hu => hi u m hu)
  rw [← mul_assoc,mul_comm (total _ _ _ _)]
  exact mul_le_mul_of_nonneg_right hs (hz _)

theorem all_tilt (s : Finset (Fin n)) (hf : ∀ u, 0 ≤ F u) (hi : ∀ i ∈ s, Away F i)
    (z : Fin n → Letter L → ℝ) (h₀ : ∀ i, z i none = 0) (hz : ∀ i l, 0 ≤ z i l) :
    total t K δ (fun u => F u * ∏ i ∈ s, (1 + z i (u i))) ≤
      total t K δ F * Real.exp (∑ i ∈ s, addCost t K δ (z i)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hs ih =>
    let f (u : Story L n) := F u * ∏ j ∈ s, (1 + z j (u j))
    have hf' (u) : 0 ≤ f u := mul_nonneg (hf u)
      (prod_nonneg fun _ _ => add_nonneg zero_le_one (hz _ _))
    have h₁ := single_tilt ht hk hd hf' (away_mul (z:=fun j l => 1+z j l)
      (hi i (mem_insert_self ..)) hs) (z i) (h₀ i) (hz i)
    refine le_trans ?_ (h₁.trans ?_)
    · apply le_of_eq
      congr 1
      funext u
      rw [prod_insert hs]
      dsimp [f]
      ring
    rw [sum_insert hs,Real.exp_add,mul_comm (Real.exp (addCost t K δ (z i))),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ih fun j hj => hi j (mem_insert_of_mem hj))
      (Real.exp_pos _).le

end XY.Square.Crown
