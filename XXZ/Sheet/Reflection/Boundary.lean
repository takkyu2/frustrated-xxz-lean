module

public import XXZ.Sheet.Reflection.Pair

/-! Overlapping auxiliary terms and rectangular contractions. -/
@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate

namespace SquareBand

namespace Reflection

open Matrix
open scoped MatrixOrder Kronecker

variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

def boundary (C : Matrix n n ℝ) (w : n → ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j => (C * diagonal w * Cᴴ) i j / (w i + w j)

theorem boundary_eq (C : Matrix n n ℝ) {w : n → ℝ} (hw : ∀ i, 0 < w i) :
    boundary C w * diagonal w + diagonal w * boundary C w = C * diagonal w * Cᴴ := by
  ext i j
  rw [Matrix.add_apply, mul_diagonal, diagonal_mul, mul_comm (w i), ← mul_add,
    add_comm (w j), boundary, Matrix.of_apply, div_mul_cancel₀ _ (add_pos (hw i) (hw j)).ne']

theorem boundary_hermitian (C : Matrix n n ℝ) {w : n → ℝ} (hw : ∀ i, 0 < w i) :
    (boundary C w).IsHermitian := by
  have h := ((PosDef.diagonal hw).posSemidef.mul_mul_conjTranspose_same C).isHermitian
  ext i j
  have he : (C * diagonal w * Cᴴ) j i = (C * diagonal w * Cᴴ) i j := by
    simpa using congrArg (fun x => x i j) h.eq
  simp only [boundary, conjTranspose_apply, star_trivial, Matrix.of_apply, he, add_comm]

theorem contraction (U : Matrix m n ℝ) (h : (1 - Uᴴ * U).PosSemidef) :
    (1 - U * Uᴴ).PosSemidef := by
  have ht := (posSemidef_self_mul_conjTranspose (1 - U * Uᴴ)).add
    (h.mul_mul_conjTranspose_same U)
  convert ht using 1
  simp only [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.mul_assoc]
  abel

theorem compress {K C : Matrix n n ℝ} (hK : K.PosSemidef) (h : (pair K C).PosSemidef)
    (U : Matrix m n ℝ) (hu : (1 - Uᴴ * U).PosSemidef) :
    (pair (U * K * Uᴴ) (U * C * Uᴴ)).PosSemidef := by
  have hp := h.mul_mul_conjTranspose_same (U ⊗ₖ U)
  have hk := hK.mul_mul_conjTranspose_same U
  have ha := contraction U hu
  convert (hp.add (hk.kronecker ha)).add (ha.kronecker hk) using 1
  have h₁ (X Y Z : Matrix m m ℝ) : X ⊗ₖ (Y - Z) = X ⊗ₖ Y - X ⊗ₖ Z := by
    ext
    simp [mul_sub]
  have h₂ (X Y Z : Matrix m m ℝ) : (Y - Z) ⊗ₖ X = Y ⊗ₖ X - Z ⊗ₖ X := by
    ext
    simp [sub_mul]
  simp only [pair, h₁, h₂, conjTranspose_kronecker, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_add, Matrix.add_mul, ← mul_kronecker_mul, Matrix.mul_one]
  abel

theorem boundary_positive (C : Matrix n n ℝ) {w : n → ℝ} (hw : ∀ i, 0 < w i)
    (hc : Cᴴ = C ∨ Cᴴ = -C) (U : Matrix m n ℝ) (hu : (1 - Uᴴ * U).PosSemidef) :
    (pair (U * boundary C w * Uᴴ) (U * C * Uᴴ)).PosSemidef := by
  have h := auxiliary_positive (PosDef.diagonal hw) (boundary_hermitian C hw)
    hc (boundary_eq C hw)
  exact compress h.1 h.2 U hu

theorem pair_form (K C X : Matrix n n ℝ) (hk : K.IsHermitian) :
    X.vec ⬝ᵥ (pair K C *ᵥ X.vec) =
    trace (K * (X * Xᴴ)) + trace (K * (Xᴴ * X)) - cross X C C := by
  have hkt : Kᵀ = K := (Matrix.isHermitian_iff_isSymm.mp hk).eq
  simp only [pair, sub_mulVec, add_mulVec, kronecker_mulVec_vec, hkt, transpose_one,
    Matrix.one_mul, Matrix.mul_one, dotProduct_sub, dotProduct_add, vec_dotProduct_vec, cross,
    conjTranspose_eq_transpose_of_trivial]
  rw [trace_mul_cycle' K X Xᵀ, trace_mul_comm K (Xᵀ * X), trace_mul_comm (C * X * Cᵀ)]
  simp only [Matrix.mul_assoc]
  ring

/-- One independent positive pair at each site and color suffices, even if
their supports overlap. -/
theorem sum_lower {ι : Type} [Fintype ι] (K C : ι → Matrix n n ℝ)
    (hk : ∀ i, (K i).IsHermitian) (h : ∀ i, (pair (K i) (C i)).PosSemidef) :
    Lower (Half.mk (∑ i, K i) C) (Half.mk (∑ i, K i) C) 0 := by
  intro X
  have hi (i : ι) : 0 ≤ trace (K i * (X * Xᴴ)) + trace (K i * (Xᴴ * X))
      - cross X (C i) (C i) := by
    rw [← pair_form _ _ _ (hk i)]
    simpa only [star_trivial] using (h i).dotProduct_mulVec_nonneg X.vec
  simp only [zero_mul, value, Matrix.sum_mul, trace_sum]
  simpa only [Finset.sum_sub_distrib, Finset.sum_add_distrib] using
    Finset.sum_nonneg (s := Finset.univ) (fun i _ => hi i)

end Reflection

end SquareBand
