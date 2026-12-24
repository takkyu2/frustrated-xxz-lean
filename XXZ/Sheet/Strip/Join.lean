module

public import XXZ.Sheet.Strip.Check

/-!
# Consecutive strip columns

A block can be treated as one column. The physical and discarded indices
are grouped separately. Lower bounds for the retained probability multiply.
-/
@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate

namespace SquareBand

namespace Strip
open Matrix Finset
open scoped MatrixOrder

variable {d f g k l : Type} [Fintype d] [Fintype f] [Fintype g] [Fintype k] [Fintype l]

def join (t : f → Mat d) (u : g → Mat d) (x : f × g) := t x.1 * u x.2

def thenCols (K : k → f → Mat d) (L : l → g → Mat d) (p : k × l) := join (K p.1) (L p.2)

theorem gram_join (t : f → Mat d) (u : g → Mat d) :
    gram (join t u) = ∑ i, t i * gram u * (t i)ᴴ := by
  simp only [gram, Fintype.sum_prod_type, join, conjTranspose_mul, Finset.mul_sum,
    Finset.sum_mul, Matrix.mul_assoc]

theorem push_join (t : f → Mat d) (u : g → Mat d) (ρ : Mat d) :
    push (join t u) ρ = push u (push t ρ) := by
  simp only [push, Fintype.sum_prod_type, join, conjTranspose_mul, Finset.mul_sum,
    Finset.sum_mul, Matrix.mul_assoc]
  rw [sum_comm]

theorem push_sum (t : f → Mat d) (x : k → Mat d) :
    ∑ i, push t (x i) = push t (∑ i, x i) := by
  simp only [push, Finset.mul_sum, Finset.sum_mul]
  rw [sum_comm]

omit [Fintype f] [Fintype g] in
theorem join_scale (t : f → Mat d) (u : g → Mat d) (a b : ℝ) :
    join (fun x => a • t x) (fun y => b • u y) = fun z => (a*b) • join t u z := by
  funext z
  rw [join, join, Matrix.smul_mul, Matrix.mul_smul, smul_smul]

variable [DecidableEq d]
variable {K : k → f → Mat d} {L : l → g → Mat d} {ρ σ τ : Mat d}

theorem Flow.thenCols (h : Flow K ρ σ) (h' : Flow L σ τ) :
    Flow (Strip.thenCols K L) ρ τ := by
  constructor
  · rw [Fintype.sum_prod_type, ← h.preserve]
    refine sum_congr rfl fun i _ => ?_
    simp only [Strip.thenCols, gram_join]
    rw [sum_comm]
    conv_rhs => unfold gram
    refine sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, h'.preserve, Matrix.mul_one]
  · rw [Fintype.sum_prod_type, sum_comm, ← h'.transport]
    refine sum_congr rfl fun i _ => ?_
    simp only [Strip.thenCols, push_join]
    rw [push_sum, h.transport]

theorem Protected.thenCols {m : k} {n : l} {a b : ℝ}
    (h : Protected K ρ σ m a) (h' : Protected L σ τ n b) :
    Protected (Strip.thenCols K L) ρ τ (m,n) (a*b) := by
  refine ⟨h.toFlow.thenCols h'.toFlow, ?_, mul_nonneg h.nonneg h'.nonneg⟩
  have hv : (∑ i, K m i * (gram (L n) - b • (1 : Mat d)) * (K m i)ᴴ).PosSemidef := by
    rw [← nonneg_iff_posSemidef]
    exact sum_nonneg fun i _ => (h'.lower.mul_mul_conjTranspose_same _).nonneg
  simp only [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.sub_mul, Matrix.smul_mul,
    sum_sub_distrib, ← Finset.smul_sum, ← gram_join] at hv
  convert hv.add (h.lower.smul h'.nonneg) using 1
  simp only [Strip.thenCols, gram, Fintype.sum_prod_type, smul_sub, smul_smul, mul_comm a b]
  abel

end Strip

end SquareBand
