module

public import J1J2.MomentTrap

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace TorusFee.Moment

open Real

variable {i j n : ℕ}

def qbin : ℕ → ℚ
  | 0 => 1
  | n+1 => (2*(n:ℚ)+1)/(2*(n+1)) * qbin n

def qterm (i j k : ℕ) := qbin (2*k) * (qbin (k+i) * qbin (k+j))
def qsum (i j : ℕ) : ℕ → ℚ
  | 0 => 0
  | n+1 => qsum i j n + qterm i j n

def amountQ (i j : ℕ) (c d : ℚ) :=
  qsum i j 128 + (256+c+d/128)*qterm i j 128

theorem cast_bin (n : ℕ) : (qbin n : ℝ) = bin n := by
  induction n with
  | zero => simp [qbin]
  | succ n ih =>
    rw [qbin,bin_recur]
    push_cast
    rw [ih]

theorem cast_term (i j k : ℕ) : (qterm i j k : ℝ) = evenTerm i j k := by
  simp [qterm,evenTerm,cast_bin]

theorem cast_sum (i j n : ℕ) :
    (qsum i j n : ℝ) = ∑ k ∈ range n, evenTerm i j k := by
  induction n with
  | zero => simp [qsum]
  | succ n ih => rw [qsum,Rat.cast_add,sum_range_succ,ih,cast_term]

theorem cast_mark (i j : ℕ) (c d : ℚ) :
    (amountQ i j c d:ℝ) = mark i j c d 128 := by
  unfold amountQ mark correction
  push_cast
  rw [cast_sum,cast_term]
  ring

theorem bound {l u c d e : ℚ}
    (a : l ≤ amountQ i j c d ∧ amountQ i j c e ≤ u)
    (hl : ∀ x : ℝ, 0 ≤ x → diff i j c d (x+128) ≤ 0)
    (hu : ∀ x : ℝ, 0 ≤ x → 0 ≤ diff i j c e (x+128)) :
    (l:ℝ) ≤ entry (2*i) (2*j) ∧ entry (2*i) (2*j) ≤ (u:ℝ) := by
  have h1 : (l:ℝ) ≤ amountQ i j c d := by exact_mod_cast a.1
  have h2 : (amountQ i j c e:ℝ) ≤ u := by exact_mod_cast a.2
  rw [cast_mark] at h1 h2
  exact ⟨h1.trans (trap hl hu).1,(trap hl hu).2.trans h2⟩

end TorusFee.Moment
end FrustratedXXZ
