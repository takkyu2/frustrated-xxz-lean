module

public import XXZ.Sheet.Reflection.Rows

/-!
# Completing a subnormalized column of a strip state

A common scalar shrinks the trial matrices. Two positive defects remain.
The first restores the identity at the entrance to a column, and the second
restores the specified virtual marginal at the exit. The extra outcomes
are rank-one matrices, with no commutativity requirement on the densities.
-/
@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate

namespace SquareBand

namespace Strip

open Matrix Finset
open scoped MatrixOrder

abbrev Mat (d : Type) := Matrix d d ℝ

variable {d : Type} [Fintype d] [DecidableEq d]

def unitAt (p : d × d) : Mat d := Matrix.single p.1 p.2 1

theorem units_sum (X : Mat d) :
    ∑ p, unitAt p * X * (unitAt p)ᴴ = X.trace • (1 : Mat d) := by
  rw [Fintype.sum_prod_type]
  simp only [unitAt, conjTranspose_single, star_one, single_mul_mul_single, one_mul, mul_one]
  ext i j
  by_cases h : i = j
  · subst j
    simp [Matrix.sum_apply, Matrix.single_apply, Matrix.trace]
  · simp [Matrix.sum_apply, Matrix.single_apply, h]
    exact sum_eq_zero fun k _ => ite_eq_right fun he => h (he.1.symm.trans he.2)

theorem units_adj_sum (X : Mat d) :
    ∑ p, (unitAt p)ᴴ * X * unitAt p = X.trace • (1 : Mat d) := by
  rw [← units_sum, ← Equiv.sum_comp (Equiv.prodComm d d)
    (fun p => unitAt p * X * (unitAt p)ᴴ)]
  simp [unitAt]

def reset (A D : Mat d) (p : d × d) := A * unitAt p * D

theorem reset_gram (A D : Mat d) :
    ∑ p, reset A D p * (reset A D p)ᴴ = (D * Dᴴ).trace • (A * Aᴴ) := by
  have h (p : d × d) : reset A D p * (reset A D p)ᴴ =
      A * (unitAt p * (D * Dᴴ) * (unitAt p)ᴴ) * Aᴴ := by
    simp only [reset, conjTranspose_mul, Matrix.mul_assoc]
  simp_rw [h]
  rw [← Finset.sum_mul, ← Finset.mul_sum, units_sum, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul]

theorem reset_output (ρ A D : Mat d) :
    ∑ p, (reset A D p)ᴴ * ρ * reset A D p = (ρ * (A * Aᴴ)).trace • (Dᴴ * D) := by
  have h (p : d × d) : (reset A D p)ᴴ * ρ * reset A D p =
      Dᴴ * ((unitAt p)ᴴ * (Aᴴ * ρ * A) * unitAt p) * D := by
    simp only [reset, conjTranspose_mul, Matrix.mul_assoc]
  simp_rw [h]
  rw [← Finset.sum_mul, ← Finset.mul_sum, units_adj_sum, Matrix.mul_smul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_assoc Aᴴ, trace_mul_comm Aᴴ, Matrix.mul_assoc]

omit [DecidableEq d] in
theorem prepare {B σ : Mat d} (hb : B.PosSemidef) (hs : σ.PosSemidef) (ht : σ.trace = 1) :
    ∃ D : Mat d, D.PosSemidef ∧ D.trace = 1 ∧ B.trace • D = B := by
  by_cases h : B.trace = 0
  · refine ⟨σ,hs,ht,?_⟩
    rw [h, zero_smul, hb.trace_eq_zero_iff.mp h]
  refine ⟨B.trace⁻¹ • B, hb.smul (inv_nonneg.mpr hb.trace_nonneg), ?_, ?_⟩
  · rw [trace_smul, smul_eq_mul, inv_mul_cancel₀ h]
  · rw [smul_smul, mul_inv_cancel₀ h, one_smul]

theorem fill {A B σ : Mat d} (ρ : Mat d) (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hs : σ.PosSemidef) (ht : σ.trace = 1) (hw : (ρ * A).trace = B.trace) :
    ∃ R : d × d → Mat d, (∑ p, R p * (R p)ᴴ) = A ∧ (∑ p, (R p)ᴴ * ρ * R p) = B := by
  obtain ⟨D,hd,htr,he⟩ := prepare hb hs ht
  let a := CFC.sqrt A
  let b := CFC.sqrt D
  have ha' : aᴴ = a := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hb' : bᴴ = b := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg D)).isHermitian
  have haa : a * a = A := CFC.sqrt_mul_sqrt_self A ha.nonneg
  have hbb : b * b = D := CFC.sqrt_mul_sqrt_self D hd.nonneg
  refine ⟨reset a b, ?_, ?_⟩
  · rw [reset_gram, ha', hb', haa, hbb, htr, one_smul]
  · rw [reset_output, ha', hb', haa, hbb, hw, he]

end Strip

end SquareBand
