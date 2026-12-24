module

public import XXZ.RotorWeight

/-!
# Uniform moment bounds remain factorial after inserting any fixed polynomial
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Spectral

open Polynomial Finset


variable {a b c d r M R ε : ℝ} {p q : P} {L : Form}

structure Admissible (M R : ℝ) (L : Form) : Prop where
  square : ∀ p, 0 ≤ L (p^2)
  shift : ∀ p, 0 ≤ L (X*p^2)
  moments : ∀ k : ℕ, |L (X^k)| ≤ M*R^k*(2*k).factorial

theorem const_mul (L : Form) (r : ℝ) (p : P) : L (C r * p) = r * L p := by
  rw [← smul_eq_C_mul,map_smul,smul_eq_mul]

theorem split_fact (hr : 0 < R) (m n : ℕ) :
    R^(m+n) * ((2*(m+n)).factorial:ℝ) ≤
      ((4*R)^m * (2*m).factorial) * ((4*R)^n * (2*n).factorial) := by
  have h : (2*(m+n)).factorial ≤
      4^(m+n) * (2*m).factorial * (2*n).factorial := by
    rw [show 4^(m+n) = (2:ℕ)^(2*(m+n)) by rw [pow_mul]; norm_num, mul_add,
      ← Nat.add_choose_mul_factorial_mul_factorial]
    gcongr
    exact Nat.choose_le_two_pow _ _
  calc
    _ ≤ R^(m+n) * (↑(4^(m+n) * (2*m).factorial * (2*n).factorial : ℕ) : ℝ) := by
      gcongr
    _ = _ := by push_cast; rw [pow_add,pow_add,mul_pow,mul_pow]; ring

theorem adjusted (hm : 0 ≤ M) (hr : 0 < R) (p : P) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ L : Form, Admissible M R L →
      ∀ k : ℕ, |L (p * X^k)| ≤ D*(4*R)^k*(2*k).factorial := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨A,ha,hA⟩ := hp
    obtain ⟨B,hb,hB⟩ := hq
    refine ⟨A+B,by positivity,?_⟩
    intro L h k
    rw [add_mul,map_add,add_mul,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hA L h k) (hB L h k))
  | monomial n c =>
    refine ⟨|c| * M*((4*R)^n * (2*n).factorial),by positivity,?_⟩
    intro L h k
    rw [← C_mul_X_pow_eq_monomial,mul_assoc,← pow_add,const_mul,abs_mul]
    have hh := h.moments (n+k)
    rw [mul_assoc] at hh
    have he := hh.trans (mul_le_mul_of_nonneg_left (split_fact hr n k) hm)
    exact (mul_le_mul_of_nonneg_left he (abs_nonneg c)).trans_eq (by ring)

theorem pivot (hm : 0 ≤ M) (hr : 0 < R) (p : P) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ L : Form, Admissible M R L → |L p| ≤ D := by
  obtain ⟨A,ha,h⟩ := adjusted hm hr p
  exact ⟨A,ha,fun L hl => by simpa using h L hl 0⟩

end XY.Square.Spectral
