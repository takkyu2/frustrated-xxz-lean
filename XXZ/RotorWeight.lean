module

public import XXZ.Rotor

/-!
# Binomial tails under factorial growth, with constants independent of the order
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Spectral

open Polynomial Finset


variable {c M R : ℝ} {n k : ℕ}

theorem bin_fact (n k : ℕ) :
    (n.choose k : ℝ) * (2*k).factorial ≤ (n * (2*(k:ℝ)))^k := by
  have h₁ : n.choose k * k.factorial ≤ n^k := by
    rw [mul_comm,← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow _ _
  have h₂ : (2*k).factorial ≤ k.factorial * (2*k)^k := by
    calc
      _ = ((2*k).choose k * k.factorial) * k.factorial := by
        rw [two_mul,Nat.add_choose_mul_factorial_mul_factorial]
      _ ≤ (2*k)^k * k.factorial := by
        rw [mul_comm ((2*k).choose k),← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.mul_le_mul_right _ (Nat.descFactorial_le_pow _ _)
      _ = _ := mul_comm _ _
  have hh := (Nat.mul_le_mul_left (n.choose k) h₂)
  rw [← mul_assoc] at hh
  have ht := hh.trans (Nat.mul_le_mul_right ((2*k)^k) h₁)
  rw [← mul_pow] at ht
  exact_mod_cast ht

theorem decay_ratio (hk : 0 < k) (hn : k ≤ n) :
    ((k:ℝ) / n)^k ≤ 2^k / n := by
  have hn' : (k:ℝ) ≤ n := by exact_mod_cast hn
  have hk' : (0:ℝ) < k := by exact_mod_cast hk
  have hp : (0:ℝ) < n := hk'.trans_le hn'
  have he : (k:ℝ) ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
  simpa using (pow_le_pow_of_le_one (div_nonneg hk'.le hp.le)
    ((div_le_one hp).mpr hn') (show 1 ≤ k from hk)).trans (by rw [pow_one]; exact div_le_div_of_nonneg_right he hp.le)

theorem rotor_weight (hm : 0 ≤ M) (hr : 0 < R) (hc : 8*c^2*R ≤ 1)
    (hk : 0 < k) (hn : k ≤ n) :
    (n.choose k : ℝ) * (((c/n)^2)^k * (M * R^k * (2*k).factorial)) ≤
      M/n * (1/2)^k := by
  have hp : (0:ℝ) < n := by exact_mod_cast hk.trans_le hn
  calc
    _ = (n.choose k * ((2*k).factorial:ℝ)) * M * ((c/n)^2 * R)^k := by
      rw [mul_pow]; ring
    _ ≤ (n * (2*(k:ℝ)))^k * M * ((c/n)^2 * R)^k := by
      gcongr
      exact bin_fact n k
    _ = M * ((k:ℝ)/n)^k * (2*c^2*R)^k := by
      rw [mul_right_comm,← mul_pow,mul_comm _ M,mul_assoc M,← mul_pow]
      congr 2
      field_simp
    _ ≤ M * (2^k/n) * (1/4)^k := by
      gcongr
      · exact decay_ratio hk hn
      linarith
    _ = M/n * (1/2)^k := by
      rw [mul_div_assoc',div_mul_eq_mul_div,mul_assoc,← mul_pow]
      norm_num
      ring

end XY.Square.Spectral
