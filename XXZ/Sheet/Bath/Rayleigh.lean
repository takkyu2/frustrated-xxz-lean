module

public import XXZ.Sheet.Bath.View

/-!
# Rayleigh comparison and arbitrary spectator systems

The matrix conventions keep the left coordinate first. The vector of a
rectangular amplitude is therefore the vectorization of its transpose.
No symmetry of the operator is required for the real quadratic estimate.
-/

@[expose] public section
noncomputable section

open Classical Finset Filter Topology
open scoped ComplexConjugate

namespace SquareBand.Bath

open Matrix Reflection
open scoped Kronecker MatrixOrder

variable {X Y : Type} [Fintype X] [Fintype Y] {A B : Mat X} {c d : ℝ}

def Rayleigh (A : Mat X) (c : ℝ) : Prop := ∀ u : X → ℝ, c * (u ⬝ᵥ u) ≤ u ⬝ᵥ (A *ᵥ u)

theorem Rayleigh.mono (h : Rayleigh A c) (hd : d ≤ c) : Rayleigh A d := by
  intro u
  exact (mul_le_mul_of_nonneg_right hd (show 0 ≤ u ⬝ᵥ u from
    sum_nonneg fun _ _ => mul_self_nonneg _)).trans (h u)

theorem Rayleigh.add (hA : Rayleigh A c) (hB : Rayleigh B d) : Rayleigh (A+B) (c+d) := by
  intro u
  rw [add_mul, add_mulVec, dotProduct_add]
  exact add_le_add (hA u) (hB u)

theorem Rayleigh.sum {ι : Type} (s : Finset ι) (H : ι → Mat X) (b : ι → ℝ)
    (h : ∀ i ∈ s, Rayleigh (H i) (b i)) : Rayleigh (∑ i ∈ s, H i) (∑ i ∈ s, b i) := by
  intro u
  rw [Finset.sum_mul, Matrix.sum_mulVec, dotProduct_sum]
  exact sum_le_sum fun i hi => h i hi u

theorem Rayleigh.relabel (h : Rayleigh A c) (e : X ≃ Y) :
    Rayleigh (Matrix.reindex e e A) c := by
  intro u
  rw [Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv, Equiv.symm_symm]
  have he (v : X → ℝ) : u ⬝ᵥ (v ∘ e.symm) = (u ∘ e) ⬝ᵥ v :=
    Fintype.sum_equiv e.symm _ _ fun i => by simp
  have hu : u ⬝ᵥ u = (u ∘ e) ⬝ᵥ (u ∘ e) := (Equiv.sum_comp e (fun i => u i * u i)).symm
  rw [he,hu]
  exact h _

theorem rayleigh_iff (A : Mat X) (e : X ≃ Y) (c : ℝ) :
    Rayleigh (Matrix.reindex e e A) c ↔ Rayleigh A c := by
  refine ⟨fun h => ?_, fun h => h.relabel e⟩
  convert h.relabel e.symm using 1
  ext
  simp

theorem Rayleigh.factor (h : Rayleigh A c) (M : Matrix X Y ℝ) :
    c * trace (M * Mᴴ) ≤ trace (A * (M * Mᴴ)) := by
  rw [trace_mul_comm, trace_mul_cycle', conjTranspose_eq_transpose_of_trivial]
  change c * (∑ i, M.col i ⬝ᵥ M.col i) ≤ ∑ i, M.col i ⬝ᵥ (A *ᵥ M.col i)
  rw [Finset.mul_sum]
  exact sum_le_sum fun _ _ => h _

theorem Rayleigh.density (h : Rayleigh A c) {ρ : Mat X} (hp : ρ.PosSemidef) :
    c * trace ρ ≤ trace (A * ρ) := by
  let M := CFC.sqrt ρ
  have hx : Mᴴ = M := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian
  have hs : M * M = ρ := CFC.sqrt_mul_sqrt_self _ hp.nonneg
  simpa only [hx, hs] using h.factor M

def pack (M : Matrix X Y ℝ) : X × Y → ℝ := Mᵀ.vec

theorem pack_surjective (X Y : Type) : Function.Surjective (pack (X := X) (Y := Y)) :=
  fun u => ⟨Matrix.of (fun i j => u (i,j)), rfl⟩

theorem pack_inner (M : Matrix X Y ℝ) : pack M ⬝ᵥ pack M = weight M := by
  rw [pack, vec_dotProduct_vec, transpose_transpose, weight, conjTranspose_eq_transpose_of_trivial]

theorem pack_bilinear (M : Matrix X Y ℝ) (A : Mat X) (B : Mat Y) :
    pack M ⬝ᵥ ((A ⊗ₖ B) *ᵥ pack M) = cross M A B := by
  rw [pack, kronecker_mulVec_vec, vec_dotProduct_vec, transpose_transpose, trace_mul_comm,
    ← cross_symm M A B, cross, conjTranspose_conjTranspose, conjTranspose_eq_transpose_of_trivial,
    conjTranspose_eq_transpose_of_trivial]

variable [DecidableEq X] [DecidableEq Y]

omit [DecidableEq X] in
theorem pack_left (M : Matrix X Y ℝ) (A : Mat X) :
    pack M ⬝ᵥ ((A ⊗ₖ (1 : Mat Y)) *ᵥ pack M) = trace (A * (M * Mᴴ)) := by
  rw [pack_bilinear, cross, conjTranspose_one, Matrix.mul_one, Matrix.mul_assoc]

omit [DecidableEq Y] in
theorem pack_right (M : Matrix X Y ℝ) (B : Mat Y) :
    pack M ⬝ᵥ (((1 : Mat X) ⊗ₖ B) *ᵥ pack M) = trace (B * (Mᴴ * M)) := by
  rw [pack_bilinear, ← cross_symm M, cross, conjTranspose_one, conjTranspose_conjTranspose,
    Matrix.mul_one, Matrix.mul_assoc]

omit [DecidableEq X] in
theorem Rayleigh.left (h : Rayleigh A c) (Y : Type) [Fintype Y] [DecidableEq Y] :
    Rayleigh (A ⊗ₖ (1 : Mat Y)) c := by
  intro u
  obtain ⟨M,rfl⟩ := pack_surjective _ _ u
  rw [pack_inner, pack_left]
  exact h.factor M

omit [DecidableEq X] in
theorem Rayleigh.right (h : Rayleigh A c) (Y : Type) [Fintype Y] [DecidableEq Y] :
    Rayleigh ((1 : Mat Y) ⊗ₖ A) c := by
  intro u
  obtain ⟨M,rfl⟩ := pack_surjective _ _ u
  rw [pack_inner, pack_right, weight, trace_mul_comm]
  simpa only [conjTranspose_conjTranspose] using h.factor Mᴴ

end SquareBand.Bath
