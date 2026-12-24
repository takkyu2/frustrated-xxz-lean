module

public import XY.Fold
public import XXZ.Sheet.Strip.Limit

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

namespace Seam

open XY Matrix Finset SquareBand
open scoped MatrixOrder

variable {X α : Type} [Fintype X] [Fintype α]

/-- Operator expectation computed from a real Gram density matrix indexed by spin configurations rather than Pauli words. -/
def value (e : α ≃ Config X) (D : Bath.Mat α) (A : Op X) : ℂ :=
  ∑ i, ∑ j, (D i j : ℂ) * A (e i) (e j)

def table (e : α ≃ Config X) (D : Bath.Mat α) : Table X :=
  fun w => value e D (wordOp w)

theorem empty (e : α ≃ Config X) (D : Bath.Mat α) : table e D [] = D.trace := by
  simp [table, value, Matrix.one_apply, Matrix.trace]

theorem expectation (e : α ≃ Config X) (D : Bath.Mat α) (A : Op X) :
    moment (table e D) A = value e D A := by
  rw [moment, ← Equiv.sum_comp e]
  refine sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp e]
  refine sum_congr rfl fun j _ => ?_
  simp [table, value, unit_entry, mul_comm, ite_and]

theorem represented [DecidableEq α] (e : α ≃ Config X) {D : Bath.Mat α}
    (hd : D.PosSemidef) : Rep (table e D) := by
  let M := CFC.sqrt D
  have h : Mᴴ * M = D := by
    have hM : Mᴴ = M := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg D)).isHermitian
    rw [hM]
    exact CFC.sqrt_mul_sqrt_self D hd.nonneg
  let ψ : α → Wave X := fun i x => M i (e.symm x)
  have he (A : Op X) : value e D A = ∑ i, ev (ψ i) A := by
    unfold value
    rw [← h]
    simp only [Matrix.mul_apply, conjTranspose_apply, star_trivial, Complex.ofReal_sum,
      Complex.ofReal_mul, sum_mul]
    conv_lhs => enter [2,x]; rw [sum_comm]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [ev, ← Equiv.sum_comp e]
    refine sum_congr rfl fun x _ => ?_
    rw [mulVec, dotProduct, ← Equiv.sum_comp e, mul_sum]
    refine sum_congr rfl fun y _ => ?_
    simp [ψ]
    ring
  have hh : table e D = family ψ := by
    funext w
    rw [table, family_apply]
    exact he _
  rw [hh]
  exact rep_family ψ

theorem normal [DecidableEq α] (e : α ≃ Config X) {D : Bath.Mat α}
    (hd : D.PosSemidef) (ht : D.trace = 1) : table e D ∈ ensembles X :=
  (represented e hd).normal (by rw [empty,ht,Complex.ofReal_one])

end Seam

end FrustratedXXZ
