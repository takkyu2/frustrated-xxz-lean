module

public import XXZ.Sheet.Reflection.Strip

/-!
# The auxiliary boundary pair

A congruence reduces the boundary inequality to a Lyapunov equation.
The right side is one Gram matrix even for skew coupling. No eigensolver,
assumption of commutation, or smallest positive spectral gap is needed.
-/
@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate

namespace SquareBand

namespace Reflection

open Matrix
open scoped MatrixOrder Kronecker

variable {n : Type} [Fintype n] [DecidableEq n]
variable {A B W K C : Matrix n n ℝ}

theorem lyapunov (ha : A.IsHermitian) (hb : B.PosDef)
    (h : (A * B + B * A).PosSemidef) : A.PosSemidef := by
  apply ha.posSemidef_iff_eigenvalues_nonneg.mpr
  intro i
  let v : n → ℝ := (ha.eigenvectorBasis i).ofLp
  have he : A *ᵥ v = ha.eigenvalues i • v := ha.mulVec_eigenvectorBasis i
  have hn : v ≠ 0 := by
    intro hz
    apply ha.eigenvectorBasis.orthonormal.ne_zero i
    exact PiLp.ext fun j => congrFun hz j
  have h₁ := hb.dotProduct_mulVec_pos hn
  have h₂ := h.dotProduct_mulVec_nonneg v
  have h₃ : star v ᵥ* A = ha.eigenvalues i • star v := by
    have hstar := congrArg star he
    rw [star_mulVec, ha.eq] at hstar
    simpa only [star_smul, star_trivial] using hstar
  rw [add_mulVec, dotProduct_add, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec _ A,
    h₃, he, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at h₂
  exact nonneg_of_mul_nonneg_left (by linarith : 0 ≤ ha.eigenvalues i * (star v ⬝ᵥ B *ᵥ v)) h₁

def pair (K C : Matrix n n ℝ) : Matrix (n × n) (n × n) ℝ :=
  (K ⊗ₖ (1 : Matrix n n ℝ)) + ((1 : Matrix n n ℝ) ⊗ₖ K) - (C ⊗ₖ C)

omit [Fintype n] in
theorem pair_hermitian (hk : K.IsHermitian) (hc : Cᴴ = C ∨ Cᴴ = -C) :
    (pair K C).IsHermitian := by
  have hcc : Cᴴ ⊗ₖ Cᴴ = C ⊗ₖ C := by
    rcases hc with h | h
    · rw [h]
    · rw [h]; ext; simp
  rw [IsHermitian, pair, conjTranspose_sub, conjTranspose_add, conjTranspose_kronecker,
    conjTranspose_kronecker, conjTranspose_kronecker, hk.eq, conjTranspose_one, hcc]

theorem pair_identity (hc : Cᴴ = C ∨ Cᴴ = -C) (h : K * W + W * K = C * W * Cᴴ) :
    let I := (1 : Matrix n n ℝ)
    let L := W ⊗ₖ I
    let R := I ⊗ₖ W
    let D := C ⊗ₖ I - I ⊗ₖ Cᴴ
    L * pair K C * R + R * pair K C * L = D * (W ⊗ₖ W) * Dᴴ := by
  have hs : Cᴴ * W * C = C * W * Cᴴ := by
    rcases hc with e | e <;> rw [e]
    simp
  have hs' : (W * Cᴴ) ⊗ₖ (Cᴴ * W) = (W * C) ⊗ₖ (C * W) := by
    rcases hc with e | e
    · rw [e]
    · rw [e]; ext; simp
  dsimp only
  simp only [pair, conjTranspose_sub, conjTranspose_kronecker, conjTranspose_one,
    conjTranspose_conjTranspose, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_add, Matrix.add_mul,
    ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, hs, hs', ← h, kronecker_add, add_kronecker]
  abel

theorem auxiliary_positive (hw : W.PosDef) (hk : K.IsHermitian) (hc : Cᴴ = C ∨ Cᴴ = -C)
    (h : K * W + W * K = C * W * Cᴴ) :
    K.PosSemidef ∧ (pair K C).PosSemidef := by
  constructor
  · apply lyapunov hk hw
    rw [h]
    exact hw.posSemidef.mul_mul_conjTranspose_same _
  let I : Matrix n n ℝ := 1
  let L := W ⊗ₖ I
  let R := I ⊗ₖ W
  let T := W⁻¹ ⊗ₖ I
  let M := pair K C
  have hs : (L * M * R + R * M * L).PosSemidef := by
    dsimp only [L, R, I, M]
    rw [pair_identity hc h]
    exact (hw.posSemidef.kronecker hw.posSemidef).mul_mul_conjTranspose_same _
  have ht : Tᴴ = T := by
    rw [show T = W⁻¹ ⊗ₖ (1 : Matrix n n ℝ) from rfl, conjTranspose_kronecker,
      hw.inv.isHermitian.eq, conjTranspose_one]
  have hd := (Matrix.isUnit_iff_isUnit_det W).mp hw.isUnit
  have h₁ : T * L = 1 := by
    simp only [T, L, I, ← mul_kronecker_mul, nonsing_inv_mul _ hd, one_mul, one_kronecker_one]
  have h₂ : L * T = 1 := by
    simp only [T, L, I, ← mul_kronecker_mul, mul_nonsing_inv _ hd, one_mul, one_kronecker_one]
  have h₃ : R * T = W⁻¹ ⊗ₖ W := by
    simp only [R, T, I, ← mul_kronecker_mul, one_mul, mul_one]
  have h₄ : T * R = W⁻¹ ⊗ₖ W := by
    simp only [R, T, I, ← mul_kronecker_mul, one_mul, mul_one]
  apply lyapunov (pair_hermitian hk hc) (hw.inv.kronecker hw)
  have ht' := hs.mul_mul_conjTranspose_same T
  rw [ht, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc T (L*M), ← Matrix.mul_assoc T L,
    h₁, one_mul, Matrix.mul_assoc M R, h₃, ← Matrix.mul_assoc T (R*M), ← Matrix.mul_assoc T R,
    h₄, Matrix.mul_assoc _ L, h₂, mul_one] at ht'
  exact ht'

end Reflection

end SquareBand
