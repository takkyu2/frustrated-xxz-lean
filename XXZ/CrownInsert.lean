module

public import XXZ.CrownSwitch

/-!
# Uniform insertion bounds for both letters of the time word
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


variable {n : ℕ} [NeZero n] {u v : Story L n} {i : Fin n} {m : Record L} {δ : ℝ}

omit [NeZero n] in
theorem insert_price (hi : u i = none) (hj : v i = some m)
    (he : ∀ j, j ≠ i → u j = v j) :
    price t K δ v = δ * rate t K m * price t K δ u := by
  unfold price
  rw [← mul_prod_erase univ _ (mem_univ i),← mul_prod_erase univ _ (mem_univ i),hj,hi]
  simp only [mass,one_mul]
  congr 1
  apply prod_congr rfl
  exact fun j hj => by rw [he j (mem_erase.mp hj).1]

theorem insert_weight (ht : 0 < t) (hk : 2*t < K) (hd : 0 < δ)
    (hi : u i = none) (hj : v i = some m) (he : ∀ j, j ≠ i → u j = v j) :
    (δ * rate t K m / 2) * weight t K δ u ≤ weight t K δ v ∧
     weight t K δ v ≤ (2 * (δ * rate t K m)) * weight t K δ u := by
  have ha := add_one hi hj he
  have hb := mul_pos (mul_pos hd (rate_pos ht hk m)) (price_pos ht hk hd u)
  have h₁ := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) ha.1
  have h₂ := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) ha.2
  rw [pow_succ] at h₁ h₂
  rw [weight,weight,insert_price hi hj he]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h₁ hb.le]
  linarith only [mul_le_mul_of_nonneg_left h₂ hb.le]

def change (u : Story L n) (i : Fin n) (l : Letter L) := Function.update u i l

omit [NeZero n] in
@[simp] theorem change_self (u : Story L n) (i : Fin n) (l : Letter L) :
    change u i l i = l := Function.update_self ..

omit [NeZero n] in
theorem change_other {j : Fin n} (h : j ≠ i) (l : Letter L) :
    change u i l j = u j := Function.update_of_ne h _ _

end XY.Square.Crown
