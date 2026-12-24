module

public import Mathlib

/-!
# A path expansion with a marked vertex and a cyclic trace identity
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls.Circuit

open Matrix Finset NormedSpace
open scoped Matrix.Norms.Operator

variable {I : Type} [Fintype I] [DecidableEq I]

section Paths

variable {R : Type} [CommSemiring R]

def path (A : Matrix I I R) : (n : ℕ) → I → I → (Fin n → I) → R
  | 0, i, j, _ => if i = j then 1 else 0
  | n+1, i, j, w => A i (w 0) * path A n (w 0) j (Fin.tail w)

theorem expand (A : Matrix I I R) (n : ℕ) (i j : I) :
    ∑ w, path A n i j w = (A^n) i j := by
  induction n generalizing i with
  | zero => simp [path,Matrix.one_apply]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => I)).sum_comp,Fintype.sum_prod_type,pow_succ',
      Matrix.mul_apply]
    simp only [Fin.consEquiv_apply,path,Fin.cons_zero,Fin.tail_cons,← Finset.mul_sum,ih]

end Paths

def label (i : I) {n : ℕ} (w : Fin n → I) (k : Fin n) : I :=
  Fin.cons (α := fun _ => I) i w k.castSucc

def tally (d : I → ℝ) (A : Matrix I I ℝ) (n : ℕ) : Matrix I I ℝ :=
  Matrix.of fun i j => ∑ w : Fin n → I, (∑ k, d (label i w k)) * path A n i j w

theorem tally_succ (d : I → ℝ) (A : Matrix I I ℝ) (n : ℕ) :
    tally d A (n+1) = diagonal d * A^(n+1) + A * tally d A n := by
  ext i j
  rw [Matrix.add_apply,diagonal_mul,Matrix.mul_apply,← expand A]
  simp only [tally,of_apply,Fin.sum_univ_succ (n := n),label,Fin.castSucc_zero,
    Fin.cons_zero,Fin.castSucc_succ,Fin.cons_succ,add_mul,sum_add_distrib,← Finset.mul_sum]
  congr 1
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => I)).sum_comp,Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply,path,Fin.cons_zero,Fin.tail_cons]
  apply sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro w _
  ring

theorem traced (d : I → ℝ) (A : Matrix I I ℝ) (n k : ℕ) :
    (tally d A n * A^k).trace = n * (diagonal d * A^(n+k)).trace := by
  induction n generalizing k with
  | zero =>
    have hz : tally d A 0 = 0 := by ext; simp [tally]
    simp [hz]
  | succ n ih =>
    rw [tally_succ,add_mul,trace_add,mul_assoc,← pow_add,mul_assoc,
      trace_mul_comm A,mul_assoc,← pow_succ,ih]
    rw [show n+(k+1) = n+1+k by omega]
    push_cast
    ring

end XY.Square.Walls.Circuit
