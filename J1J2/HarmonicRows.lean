module

public import J1J2.HarmonicRecur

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

theorem edge (n : ℕ) : (2*(n:ℝ)+3)*coef (n+2) 0 =
    4*n*coef (n+1) 1 + 3*coef n 2 - 2*n*coef n 0 := by
  have h := star n 0
  have k := star 0 n
  rw [symm_coef 2 (n+2),symm_coef 2 n,symm_coef 0 (n+2),symm_coef 0 n,
    symm_coef (0+1) (n+1)] at k
  norm_num at k h
  linear_combination (3/2)*h - ((2*(n:ℝ)+3)/2)*k

theorem first_zero : coef 1 0 = 0 := by
  change entry 1 0 = 0
  have ht (k : ℕ) : Moment.term 1 0 k = 0 := by
    simp only [Moment.term,coefficient,Nat.even_iff,Nat.add_zero]
    split_ifs <;> first | omega | ring
  simp only [entry,partialSum,ht,sum_const_zero,ciSup_const]

theorem two_zero : coef 2 0 = 2*entry 2 0 - entry 0 0 := by
  rw [coef]
  simp only [left,right]

theorem one_one : coef 1 1 = (3*entry 2 2-entry 2 0)/2 := by
  change entry 1 1 = _
  have h := recur 0 1
  norm_num at h
  rw [Moment.symm 0 2] at h
  linarith only [h]

variable {N : ℕ} {a b : ℕ → ℕ → ℝ}

/-- Triangular moment recurrence determined by a finite set of base entries. -/
structure Rows (N : ℕ) (a : ℕ → ℕ → ℝ) : Prop where
  symm : ∀ i j, i ≤ N → j ≤ N → a i j = a j i
  edge : ∀ n, 0 < n → n+2 ≤ N →
    (2*(n:ℝ)+3)*a (n+2) 0 = 4*n*a (n+1) 1 + 3*a n 2 - 2*n*a n 0
  axis : ∀ n, n+2 ≤ N →
    (2*(n:ℝ)+3)*a (n+2) 1+(2*n+1)*a n 1 = 4*(n+1)*a (n+1) 0
  star : ∀ n m, m ≤ n → n+2 ≤ N →
    (2*(n:ℝ)+3)*(a (n+2) (m+2)+a (n+2) m)+
      (2*n+1)*(a n (m+2)+a n m) = 8*(n+1)*a (n+1) (m+1)

theorem rows_coef (N : ℕ) : Rows N coef :=
  ⟨fun i j _ _ => symm_coef i j,fun n _ _ => edge n,fun n _ => axis n,
    fun n m _ _ => star n m⟩

theorem Rows.agree (ha : Rows N a) (hb : Rows N b)
    (h00 : a 0 0 = b 0 0) (h10 : a 1 0 = b 1 0)
    (h11 : a 1 1 = b 1 1) (h20 : a 2 0 = b 2 0)
    {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) : a i j = b i j := by
  suffices h : ∀ i, i ≤ N → ∀ j, j ≤ i → a i j = b i j by
    rcases le_total j i with he|he
    · exact h i hi j he
    rw [ha.symm i j hi hj,hb.symm i j hi hj]
    exact h j hj i he
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro h j hj
    match n with
    | 0 =>
      obtain rfl : j = 0 := by omega
      exact h00
    | 1 =>
      interval_cases j
      · exact h10
      · exact h11
    | n+2 =>
      have pp : 0 < 2*(n:ℝ)+3 := by positivity
      induction j using Nat.strong_induction_on with
      | ind j hk =>
        have recu (i k : ℕ) (hi : i ≤ n) (hk' : k ≤ n+2) (he : i < j ∨ k < n+2) :
            a i k = b i k := by
          rcases le_total k i with hl|hl
          · exact ih i (by omega) (by omega) k hl
          rw [ha.symm i k (by omega) (by omega),hb.symm i k (by omega) (by omega)]
          by_cases h' : k = n+2
          · subst k
            exact hk i (by omega) (by omega)
          exact ih k (by omega) (by omega) i hl
        match j with
        | 0 =>
          by_cases h' : n=0
          · subst n
            exact h20
          have he := ha.edge n (by omega) h
          rw [ih (n+1) (by omega) (by omega) 1 (by omega),
            recu n 2 le_rfl (by omega) (by omega),ih n (by omega) (by omega) 0 (by omega)] at he
          exact mul_left_cancel₀ pp.ne' (he.trans (hb.edge n (by omega) h).symm)
        | 1 =>
          have he := ha.axis n h
          rw [recu n 1 le_rfl (by omega) (by omega),
            ih (n+1) (by omega) (by omega) 0 (by omega)] at he
          exact mul_left_cancel₀ pp.ne' (add_right_cancel (he.trans (hb.axis n h).symm))
        | j+2 =>
          have he := ha.star n j (by omega) h
          rw [hk j (by omega) (by omega),
            recu n (j+2) le_rfl hj (by omega), ih n (by omega) (by omega) j (by omega),
            ih (n+1) (by omega) (by omega) (j+1) (by omega)] at he
          exact add_right_cancel (mul_left_cancel₀ pp.ne'
            (add_right_cancel (he.trans (hb.star n j (by omega) h).symm)))

end TorusFee.Harmonic
end FrustratedXXZ
