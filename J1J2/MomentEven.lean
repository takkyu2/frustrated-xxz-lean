module

public import J1J2.MomentRecur

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace TorusFee.Moment

open Real

variable {i j n : ℕ}

def evenTerm (i j n : ℕ) := bin (2*n) * (bin (n+i)*bin (n+j))

theorem even_nonneg (i j n : ℕ) : 0 ≤ evenTerm i j n :=
  mul_nonneg (bin_pos _).le (mul_nonneg (bin_pos _).le (bin_pos _).le)

theorem parity (i j n : ℕ) :
    term (2*i) (2*j) (2*n) = evenTerm i j n ∧ term (2*i) (2*j) (2*n+1) = 0 := by
  simp [term,coefficient,Nat.even_iff,evenTerm,bin,mul_add]

theorem partial_pair (i j n : ℕ) :
    partialSum (2*i) (2*j) (2*n) = ∑ k ∈ range n, evenTerm i j k := by
  induction n with
  | zero => simp [partialSum]
  | succ n ih =>
    unfold partialSum at *
    rw [mul_add,mul_one,show 2*n+2=2*n+1+1 by omega,sum_range_succ,sum_range_succ,
      sum_range_succ _ n,ih,(parity i j n).1,(parity i j n).2,add_zero]

theorem tend_double : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
  tendsto_atTop_mono (fun i => show i ≤ 2*i by omega) tendsto_id

theorem tend_even (i j : ℕ) :
    Tendsto (fun n => ∑ k ∈ range n, evenTerm i j k) atTop (𝓝 (entry (2*i) (2*j))) :=
  ((tend (2*i) (2*j)).comp tend_double).congr (partial_pair i j)

def above (i j : ℕ) (x : ℝ) :=
  (4*x+1)*(4*x+3)*(2*(x+i)+1)*(2*(x+j)+1)
def below (i j : ℕ) (x : ℝ) :=
  (4*x+2)*(4*x+4)*(2*(x+i)+2)*(2*(x+j)+2)

theorem ratio (i j n : ℕ) :
    evenTerm i j (n+1) = above i j n / below i j n * evenTerm i j n := by
  unfold evenTerm above below
  rw [show 2*(n+1)=2*n+1+1 by omega,show n+1+i=n+i+1 by omega,
    show n+1+j=n+j+1 by omega,bin_recur (2*n+1),bin_recur (2*n),bin_recur (n+i),
    bin_recur (n+j)]
  push_cast
  field_simp
  ring

theorem small (i j n : ℕ) : evenTerm i j n ≤ bin (2*n) := by
  have ht (k) : bin k ≤ 1 := (wallis_anti (show 0 ≤ 2*k by omega)).trans_eq wallis_zero
  exact mul_le_of_le_one_right (bin_pos _).le ((mul_le_of_le_one_right (bin_pos _).le (ht _)).trans (ht _))

theorem small_scaled (i j n : ℕ) :
    (n:ℝ)*evenTerm i j n ≤ (2/π)*bin (2*n) := by
  have he : (n:ℝ)*(bin (n+i)*bin (n+j)) ≤ 2/π := by
    by_cases hn : n=0
    · subst n; simp; positivity
    let m := 2*n-1
    have hm : m+1=2*n := by unfold m; omega
    rw [← wallis_mul m, mul_assoc]
    have hn' : (n:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast (show n ≤ m+1 by omega)
    exact mul_le_mul hn' (mul_le_mul (wallis_anti (show m ≤ 2*(n+i) by omega))
      (wallis_anti (show m+1 ≤ 2*(n+j) by omega)) (bin_pos _).le (wallis_pos _).le)
      (mul_nonneg (bin_pos _).le (bin_pos _).le) (by positivity)
  rw [evenTerm,mul_left_comm,mul_comm (2/π)]
  exact mul_le_mul_of_nonneg_left he (bin_pos _).le

end TorusFee.Moment
end FrustratedXXZ
