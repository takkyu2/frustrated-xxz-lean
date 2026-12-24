module

public import XXZ.CrownFiber

/-!
# A finite integration functional and a uniform single-slot comparison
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

variable {δ : ℝ} {F G : Story L n → ℝ}

def total (t K δ : ℝ) (F : Story L n → ℝ) := ∑ u, weight t K δ u * F u

theorem total_add (F G : Story L n → ℝ) :
    total t K δ (fun u => F u + G u) = total t K δ F + total t K δ G := by
  simp only [total,mul_add,sum_add_distrib]

theorem total_times (F : Story L n → ℝ) (s : ℝ) :
    total t K δ (fun u => F u * s) = total t K δ F * s := by
  simp only [total,Finset.sum_mul,mul_assoc]

theorem total_parts (F : Story L n → ℝ) (i : Fin n) :
    total t K δ F = pay t K δ F i none + ∑ m, pay t K δ F i (some m) := by
  rw [total,sum_by_time _ i,Fintype.sum_option]
  rfl

theorem total_pay (F : Story L n → ℝ) (i : Fin n) (a : Letter L → ℝ) :
    total t K δ (fun u => F u * a (u i)) =
      pay t K δ F i none * a none + ∑ m, pay t K δ F i (some m) * a (some m) := by
  have he (l : Letter L) : pay t K δ (fun u => F u * a (u i)) i l = pay t K δ F i l * a l := by
    rw [pay,pay,Finset.sum_mul]
    refine sum_congr rfl fun u hu => ?_
    rw [(mem_filter.mp hu).2,mul_assoc]
  rw [total_parts _ i,he]
  simp_rw [he]

variable (ht : 0 < t) (hk : 2*t < K) (hd : 0 < δ)
include ht hk hd

theorem total_nn (hf : ∀ u, 0 ≤ F u) : 0 ≤ total t K δ F :=
  sum_nonneg fun u _ => mul_nonneg (weight_pos ht hk hd u).le (hf u)

theorem total_mono (h : ∀ u, F u ≤ G u) : total t K δ F ≤ total t K δ G :=
  sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (h u) (weight_pos ht hk hd u).le

theorem pay_nn (hf : ∀ u, 0 ≤ F u) (i : Fin n) (l : Letter L) : 0 ≤ pay t K δ F i l :=
  sum_nonneg fun u _ => mul_nonneg (weight_pos ht hk hd u).le (hf u)

theorem pay_le_total (hf : ∀ u, 0 ≤ F u) (i : Fin n) :
    pay t K δ F i none ≤ total t K δ F := by
  rw [total_parts _ i]
  exact le_add_of_nonneg_right (sum_nonneg fun m _ => pay_nn ht hk hd hf i _)

theorem pay_cap (hf : ∀ u, 0 ≤ F u) (m : Record L)
    (fixed : ∀ u, u i = none → F (change u i (some m)) = F u) :
    pay t K δ F i (some m) ≤ (2 * (δ * rate t K m)) * total t K δ F :=
  (compare_letter ht hk hd F hf fixed).2.trans (mul_le_mul_of_nonneg_left
    (pay_le_total ht hk hd hf i) (mul_nonneg (by norm_num) (mul_pos hd (rate_pos ht hk m)).le))

end XY.Square.Crown
