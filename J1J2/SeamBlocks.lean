module

public import J1J2.SeamLanes

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

namespace Seam

open XY Matrix Finset SquareBand
open scoped MatrixOrder

namespace Lane

open SquareBand.Gram


variable {n k : ℕ} {g : Layout}

def join (b : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => join b f k ||| ((f k % 2^b) <<< (b*k))

theorem high_zero (b : ℕ) (f : ℕ → ℕ) (k r : ℕ) (h : b*k ≤ r) :
    (join b f k).testBit r = false := by
  induction k with
  | zero => simp [join]
  | succ k ih =>
    rw [Nat.mul_succ] at h
    have ht : ¬ r - b*k < b := by omega
    simp only [join,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow,
      ih (by omega),decide_eq_false ht,Bool.false_and,Bool.and_false,Bool.false_or]

theorem joined_bit (b : ℕ) (f : ℕ → ℕ) (i r : ℕ) (hi : i < k) (hr : r < b) :
    (join b f k).testBit (b*i+r) = (f i).testBit r := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [join,Nat.testBit_or,Nat.testBit_shiftLeft]
    by_cases he : i=k
    · subst i
      simp [high_zero b f k _ (show b*k ≤ b*k+r by omega),Nat.testBit_mod_two_pow,hr]
    have hik : i < k := by omega
    have hh := Nat.mul_le_mul_left b hik
    rw [Nat.mul_succ] at hh
    have hn : ¬ b*i+r ≥ b*k := by omega
    simp [ih hik,hn]

theorem read_join (hg : g.width ≤ g.stride) (f : ℕ → ℕ)
    {i j : ℕ} (hi : i < k) (hj : j < n) :
    get g (join (g.stride*n) f k) (i*n+j) = get g (f i) j := by
  suffices field g (join (g.stride*n) f k) (i*n+j) = field g (f i) j by rw [get,get,this]
  apply Nat.eq_of_testBit_eq
  intro r
  simp only [field,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  by_cases hr : r < g.width
  · have he := Nat.mul_le_mul_left g.stride hj
    rw [Nat.mul_succ] at he
    rw [show g.stride*(i*n+j)+r=g.stride*n*i+(g.stride*j+r) by ring,
      joined_bit _ _ _ _ hi (by omega)]
  simp [hr]

theorem flat (l : ℕ → ℤ) (k n : ℕ) :
    ∑ a ∈ range (k*n), l a = ∑ i : Fin k, ∑ j : Fin n, l (i.val*n+j.val) := by
  rw [← Fin.sum_univ_eq_sum_range,← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  change l (j.val+n*i.val) = _
  rw [mul_comm n,add_comm]

def blockDot (g : Layout) (k n : ℕ) (f v : ℕ → ℕ) :=
  inner g (k*n) (join (g.stride*n) f k) (join (g.stride*n) v k)

theorem blockDot_eq (h : fits g (k*n)) (f v : ℕ → ℕ) :
    blockDot g k n f v = ∑ i : Fin k, ∑ j : Fin n,
      get g (f i.val) j.val * get g (v i.val) j.val := by
  rw [blockDot,inner_eq h,flat]
  simp only [fits,Format.ready,Bool.and_eq_true,decide_eq_true_eq] at h
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    rw [read_join h.1.1.1.2 _ i.isLt j.isLt,read_join h.1.1.1.2 _ i.isLt j.isLt]

end Lane

end Seam

end FrustratedXXZ
