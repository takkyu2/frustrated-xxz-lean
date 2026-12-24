module

public import J1J2.CuspWeights

@[expose] public section
noncomputable section

open Finset

namespace FrustratedXXZ.CuspBound.Squares

variable {m n : ℕ} {h A : ℝ}

/-- Control a polynomial at zero from a bound on x times its absolute
value at the m positive square nodes. No interpolation denominators
are evaluated by the kernel. -/
theorem endpoint (a : ℕ → ℝ) (hh : 0 < h) (ha : 0 ≤ A)
    (hy : ∀ i : ℕ, i < m →
      (h*((i:ℝ)+1)^2) * |value a m (h*((i:ℝ)+1)^2)| ≤ A) :
    h * |value a m 0| ≤ 4 * A := by
  let B : ℝ := m.centralBinom
  let f (k : ℕ) := weight m k * value a m (h*((k:ℝ)-m)^2)
  have hb : 0 < B := by unfold B; exact_mod_cast Nat.centralBinom_pos m
  have hw (k : ℕ) : |weight m k| ≤ B := by
    rw [magnitude]
    unfold B; exact_mod_cast Nat.choose_le_centralBinom k m
  have he : |f m| = B * |value a m 0| := by
    simp only [f,abs_mul,magnitude,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero]
    rfl
  have he' (i k : ℕ) (hi : i < m) (hk : ((k:ℝ)-m)^2 = ((i:ℝ)+1)^2) :
      h * |f k| ≤ B*A * (1/((i:ℝ)+1)^2) := by
    unfold f
    rw [hk,abs_mul,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
    calc
      _ = |weight m k| * (h*((i:ℝ)+1)^2 * |value a m (h*((i:ℝ)+1)^2)|) := by ring
      _ ≤ B * A := mul_le_mul (hw k) (hy i hi) (by positivity) hb.le
  apply le_of_mul_le_mul_left _ hb
  rw [mul_left_comm B,← he,balanced f (cancels a m h),abs_neg]
  calc
    _ ≤ h * ∑ i ∈ range m, |f (m-1-i) + f (m+(i+1))| :=
      mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) hh.le
    _ ≤ ∑ i ∈ range m, (2*(B*A)) * (1/((i:ℝ)+1)^2) := by
      rw [mul_sum]
      apply sum_le_sum
      intro i hi
      have hlt := mem_range.mp hi
      have hr := he' i (m+(i+1)) hlt (by push_cast; ring)
      have hl := he' i (m-1-i) hlt (by
        rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega)]
        push_cast
        ring)
      apply (mul_le_mul_of_nonneg_left (abs_add_le ..) hh.le).trans
      linarith only [hr,hl]
    _ ≤ B * (4*A) := by
      rw [← mul_sum]
      linarith only [mul_le_mul_of_nonneg_left (tail m) (show 0 ≤ 2*(B*A) by positivity)]

end FrustratedXXZ.CuspBound.Squares
