module

public import XXZ.Sheet.Strip.Density

/-!
# Exact consistency of open strip states

No limiting density matrix is required. Either adjoining block can be
traced out exactly, even if the length of that block varies.
-/
@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate

namespace SquareBand

namespace Strip
open Matrix Finset
open scoped MatrixOrder Kronecker

variable {d f g k l : Type} [Fintype d] [Fintype f] [Fintype g] [Fintype k] [Fintype l]

omit [Fintype f] [Fintype g] in
theorem density_join (t : f → Mat d) (u : g → Mat d) (ρ : Mat d) (i j : f) (x y : g) :
    density (join t u) ρ (i,x) (j,y) =
    ((u x)ᴴ * ((t i)ᴴ * ρ * t j) * u y).trace := by
  simp only [density, Matrix.of_apply, join, conjTranspose_mul, Matrix.mul_assoc]

omit [Fintype f] [Fintype g] in
theorem state_join (K : k → f → Mat d) (L : l → g → Mat d) (ρ : Mat d)
    (i j : f) (x y : g) :
    state (thenCols K L) ρ (i,x) (j,y) =
    ∑ a, ∑ b, ((L b x)ᴴ * ((K a i)ᴴ * ρ * K a j) * L b y).trace := by
  rw [state, Matrix.sum_apply, Fintype.sum_prod_type]
  simp only [thenCols, density_join]

variable [DecidableEq d] {K : k → f → Mat d} {L : l → g → Mat d} {ρ σ τ : Mat d}

omit [Fintype f] in
theorem Flow.erase_right (h : Flow L σ τ) (K : k → f → Mat d) (ρ : Mat d) (i j : f) :
    ∑ x, state (Strip.thenCols K L) ρ (i,x) (j,x) = state K ρ i j := by
  simp_rw [state_join]
  rw [sum_comm, state, Matrix.sum_apply]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  let A := (K a i)ᴴ * ρ * K a j
  change (∑ b, ∑ x, ((L b x)ᴴ * A * L b x).trace) = A.trace
  have t (b : l) : ∑ x, ((L b x)ᴴ * A * L b x).trace = (A * gram (L b)).trace := by
    rw [← trace_push, push, trace_sum]
  simp_rw [t]
  rw [← trace_sum, ← Finset.mul_sum, h.preserve, Matrix.mul_one]

omit [Fintype g] in
theorem Flow.erase_left (h : Flow K ρ σ) (L : l → g → Mat d) (x y : g) :
    ∑ i, state (Strip.thenCols K L) ρ (i,x) (i,y) = state L σ x y := by
  simp_rw [state_join]
  rw [sum_comm]
  have sw (v : f → l → ℝ) : (∑ i, ∑ b, v i b) = ∑ b, ∑ i, v i b := sum_comm
  simp_rw [sw]
  rw [sum_comm, state, Matrix.sum_apply]
  refine sum_congr rfl fun b _ => ?_
  simp_rw [← trace_sum, ← Finset.sum_mul, ← Finset.mul_sum]
  change ((L b x)ᴴ * (∑ a, push (K a) ρ) * L b y).trace = _
  rw [h.transport]
  rfl

theorem restrict_left [DecidableEq g] (X : Mat (f × g)) (Y A : Mat f)
    (h : ∀ i j, ∑ x, X (i,x) (j,x) = Y i j) :
    (X * (A ⊗ₖ (1 : Mat g))).trace = (Y * A).trace := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, sum_ite_eq',
    mem_univ, ↓reduceIte]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, h]

theorem restrict_right [DecidableEq f] (X : Mat (f × g)) (Y A : Mat g)
    (h : ∀ x y, ∑ i, X (i,x) (i,y) = Y x y) :
    (X * ((1 : Mat f) ⊗ₖ A)).trace = (Y * A).trace := by
  simp only [Matrix.trace, diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, mul_ite,
    mul_zero, ← ite_sum_zero, sum_ite_eq', mem_univ, ↓reduceIte]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul, h]

end Strip

end SquareBand
