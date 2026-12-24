module

public import J1J2.MomentValue

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace TorusFee.Moment

open Real

variable {i j n : ℕ}

theorem bridge (i k : ℕ) :
    (2*(i:ℝ)+3)*coefficient (k+i+2) - (2*i+1)*coefficient (k+i) =
      2*((2*(k:ℝ)+1)/(2*(k+1))) * (((i:ℝ)+1)*coefficient (k+i+2) -
        i*coefficient (k+i)) := by
  have he := co_recur (k+i)
  push_cast at he
  field_simp
  linear_combination he

theorem move (i j k : ℕ) :
    (2*(i:ℝ)+3)*term (i+2) (j+1) k - (2*i+1)*term i (j+1) k =
    2*(i+1)*term (i+1) j (k+1) - 2*i*term (i-1) j (k+1) := by
  have hp : (i:ℝ) * coefficient (k+1+(i-1)) = i * coefficient (k+i) := by
    cases i
    · simp
    rename_i b
    rw [show k+1+(b+1-1)=k+(b+1) by omega]
  unfold term
  rw [bin_recur k,show k+(i+2)=k+i+2 by omega,
    show k+1+(i+1)=k+i+2 by omega,show k+1+j=k+(j+1) by omega]
  linear_combination (bin k * coefficient (k+(j+1))) * bridge i k +
    2*((2*(k:ℝ)+1)/(2*(k+1)))*bin k * coefficient (k+(j+1))*hp

theorem initial (i j : ℕ) :
    2*((i:ℝ)+1)*term (i+1) j 0 - 2*i*term (i-1) j 0 = 0 := by
  cases i with
  | zero => simp [term,coefficient]
  | succ i =>
    simp only [term,Nat.zero_add,bin_zero,one_mul,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one]
    linear_combination 2 * coefficient j * co_recur i

theorem move_sum (i j N : ℕ) :
    (2*(i:ℝ)+3)*partialSum (i+2) (j+1) N - (2*i+1)*partialSum i (j+1) N =
    2*(i+1)*partialSum (i+1) j (N+1) - 2*i*partialSum (i-1) j (N+1) := by
  unfold partialSum
  rw [sum_range_succ' (term (i+1) j), sum_range_succ' (term (i-1) j)]
  have hu := sum_congr (s₁:=range N) rfl (fun k _ => move i j k)
  simp only [sum_sub_distrib,← Finset.mul_sum] at hu
  linear_combination hu - initial i j

theorem recur (i j : ℕ) :
    (2*(i:ℝ)+3)*entry (i+2) (j+1) - (2*i+1)*entry i (j+1) =
    2*(i+1)*entry (i+1) j - 2*i*entry (i-1) j := by
  have he := ((tend (i+2) (j+1)).const_mul (2*(i:ℝ)+3)).sub
    ((tend i (j+1)).const_mul (2*(i:ℝ)+1))
  have hh := (((tend (i+1) j).const_mul (2*((i:ℝ)+1))).sub
    ((tend (i-1) j).const_mul (2*(i:ℝ)))).comp (tendsto_add_atTop_nat 1)
  exact tendsto_nhds_unique (he.congr (move_sum i j)) hh

end TorusFee.Moment
end FrustratedXXZ
