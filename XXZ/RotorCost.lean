module

public import XXZ.FormBound

/-!
# A weighted norm inequality for the polynomial rotation
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Spectral

open Polynomial Finset

variable {a b c d r M R ε : ℝ} {p q : P} {L : Form}

def coeff (n k : ℕ) (a : ℝ) := (n.choose k:ℝ) * a^k

theorem expand (p : P) (a : ℝ) (L : Form) (n : ℕ) :
    L (p*(1+C a*X)^n) = L p +
    ∑ k ∈ (range (n+1)).erase 0, coeff n k a * L (p*X^k) := by
  rw [add_comm 1,add_pow,mul_sum,map_sum,← add_sum_erase _ _ (mem_range.mpr (Nat.succ_pos n))]
  congr 1
  · simp
  refine sum_congr rfl fun k _ => ?_
  have hh : p * ((C a * X)^k * 1^(n-k) * (n.choose k:P)) = C (coeff n k a) * (p * X^k) := by
    simp only [coeff,map_mul,map_natCast,map_pow,mul_pow,one_pow]
    ring
  rw [hh,const_mul]

theorem nearby (hm : 0 ≤ M) (hr : 0 < R) (hc : 8*c^2*R ≤ 1)
    (hb : ∀ k : ℕ, |L (p * X^k)| ≤ M*R^k*(2*k).factorial) (n : ℕ) :
    L (p * (1+C ((c/n)^2)*X)^n) ≤ L p + M/n * 2 := by
  rw [expand]
  apply add_le_add_right
  let I := (range (n+1)).erase 0
  calc
    _ ≤ ∑ k ∈ I, M/n * (1/2)^k := by
      refine sum_le_sum fun k hk => ?_
      obtain ⟨hk,hkn⟩ := mem_erase.mp hk
      have hh := rotor_weight hm hr hc (Nat.pos_of_ne_zero hk)
        (Nat.le_of_lt_succ (mem_range.mp hkn))
      rw [coeff,mul_assoc]
      refine le_trans ?_ hh
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hb k)) (by positivity)) (by positivity)
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have h := (hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num))
      exact (h.summable.sum_le_tsum I (fun _ _ => by positivity)).trans_eq
        (h.tsum_eq.trans (by norm_num))

theorem rotor_bound (h : Admissible M R L) (n : ℕ) (a : ℝ) (p : P) :
    L ((p*(rotor a n).1)^2) ≤ L (p^2 * (1+C (a^2)*X)^n) := by
  have hh := h.shift (p*(rotor a n).2)
  rw [← balance,mul_add,← mul_pow,map_add]
  exact le_add_of_nonneg_right (by convert hh using 2; ring)

end XY.Square.Spectral
