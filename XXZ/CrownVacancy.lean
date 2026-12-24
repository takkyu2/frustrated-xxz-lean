module

public import XXZ.CrownRates

/-!
# Conditional lower bounds in a sufficiently fine fixed-volume mesh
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

def Fine (t K δ : ℝ) (L : ℕ) := (∑ m : Record L, 2 * (δ * rate t K m)) ≤ 1

theorem fine_limit (t K β : ℝ) (L : ℕ) :
    ∀ᶠ n in atTop, Fine t K (Disk.dt n * β) L := by
  have he (m : Record L) : Tendsto (fun n => 2 * (Disk.dt n * β * rate t K m))
      atTop (𝓝 0) := by
    simpa using (((Disk.dt_pos.mono_right nhdsWithin_le_nhds).mul_const β).mul_const
      (rate t K m)).const_mul 2
  have h := tendsto_finsetSum univ fun m _ => he m
  rw [sum_const_zero] at h
  exact h.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1))

variable (ht : 0 < t) (hk : 2*t < K) (hd : 0 < δ) (hs : Fine t K δ L)
include ht hk hd hs

theorem floor_idle (hf : ∀ u, 0 ≤ F u) (hi : Away F i) :
    total t K δ F ≤ 2 * pay t K δ F i none := by
  rw [total_parts _ i,two_mul]
  apply add_le_add_right
  calc
    _ ≤ ∑ m : Record L, 2 * (δ * rate t K m) * pay t K δ F i none :=
      sum_le_sum fun m _ => (compare_letter ht hk hd F hf (fun u hu => hi u m hu)).2
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_of_le_one_left (pay_nn ht hk hd hf _ _) hs

theorem floor_mark (hf : ∀ u, 0 ≤ F u) (hi : Away F i) (m : Record L) :
    δ * rate t K m / 4 * total t K δ F ≤ pay t K δ F i (some m) := by
  refine le_trans ?_ (compare_letter ht hk hd F hf (fun u hu => hi u m hu)).1
  linarith only [mul_le_mul_of_nonneg_left (floor_idle ht hk hd hs hf hi)
    (mul_pos hd (rate_pos ht hk m)).le]

theorem floor_hit (hf : ∀ u, 0 ≤ F u) (hi : Away F i) (D : Fin n → Finset (Record L)) :
    (∑ m ∈ D i, δ * rate t K m) / 4 * total t K δ F ≤
      total t K δ (fun u => F u * accept D i (u i)) := by
  rw [total_pay]
  simp only [accept,mul_zero,zero_add,mul_ite,mul_one,← sum_filter,
    show univ.filter (· ∈ D i) = D i by ext; simp,Finset.sum_div,Finset.sum_mul]
  exact sum_le_sum fun m _ => floor_mark ht hk hd hs hf hi m

end XY.Square.Crown
