module

public import J1J2.BinTail

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace TorusFee.Moment

open Real

variable {i j n : ℕ}

def term (i j k : ℕ) := bin k * (coefficient (k+i) * coefficient (k+j))
def partialSum (i j N : ℕ) := ∑ k ∈ range N, term i j k
def entry (i j : ℕ) := ⨆ N, partialSum i j N

theorem co_bound (a : ℕ) : 0 ≤ coefficient a ∧ coefficient a ≤ wallis a := by
  unfold coefficient
  split
  · exact ⟨(wallis_pos _).le,le_rfl⟩
  exact ⟨le_rfl,(wallis_pos _).le⟩

theorem term_range (i j k : ℕ) :
    0 ≤ term i j k ∧ term i j k ≤ bin k * wallis k^2 := by
  refine ⟨mul_nonneg (bin_pos _).le (mul_nonneg (co_bound _).1 (co_bound _).1),?_⟩
  rw [term,sq]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul ((co_bound _).2.trans (wallis_anti (by omega)))
      ((co_bound _).2.trans (wallis_anti (by omega))) (co_bound _).1 (wallis_pos _).le)
    (bin_pos _).le

theorem finite (i j : ℕ) : BddAbove (Set.range (partialSum i j)) := by
  refine ⟨1+2*(2/π),?_⟩
  rintro _ ⟨N,rfl⟩
  cases N with
  | zero => simp [partialSum]; positivity
  | succ N =>
    rw [partialSum,sum_range_succ']
    have h : (∑ k ∈ range N, term i j (k+1)) ≤ 2*Momentum.fee 1 N := by
      rw [Momentum.fee,Finset.mul_sum]
      refine sum_le_sum fun k _ => (term_range i j (k+1)).2.trans ?_
      linarith only [mul_le_mul_of_nonneg_right (bin_le k) (sq_nonneg (wallis (k+1)))]
    have he := tail_bound (j:=1) le_rfl 0 N
    have hz := (term_range i j 0).2
    simp [Momentum.fee] at he
    simp [wallis_zero] at hz
    unfold Momentum.fee at h
    linarith

theorem tend (i j : ℕ) : Tendsto (partialSum i j) atTop (𝓝 (entry i j)) := by
  have hm : Monotone (partialSum i j) := monotone_nat_of_le_succ fun k => by
    rw [partialSum,partialSum,sum_range_succ]
    exact le_add_of_nonneg_right (term_range ..).1
  exact tendsto_atTop_ciSup hm (finite i j)

theorem symm (i j : ℕ) : entry i j = entry j i := by
  simp only [entry,partialSum,term,mul_comm (coefficient (_+i)) (coefficient (_+j))]

theorem co_recur (a : ℕ) :
    ((a:ℝ)+2)*coefficient (a+2) = ((a:ℝ)+1)*coefficient a := by
  simp only [coefficient,Nat.even_iff,show (a+2)%2 = a%2 by omega]
  split
  · rw [wallis_recur]
    field_simp
  simp

end TorusFee.Moment
end FrustratedXXZ
