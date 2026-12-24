module

public import XXZ.Sheet.Gram.Dot

/-! Positive Gram tests and a full-block arithmetic regression invariant. -/
@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate

namespace SquareBand

namespace Gram

variable {w b k : ℕ}

def gram {ι : Type} (w b k : ℕ) (x : ι → ℕ) : Matrix ι ι ℝ :=
  Matrix.of fun i j => (dot w b k (unpack w b (x i) k) (unpack w b (x j) k) : ℝ)

def factor {ι : Type} (w k : ℕ) (x : ι → ℕ) : Matrix ι (Fin k) ℝ :=
  Matrix.of fun i j => (entry w (x i) j : ℝ)

theorem gram_eq {ι : Type} (h : k * (2 ^ w) ^ 2 < 2 ^ b) (x : ι → ℕ) :
    gram w b k x = factor w k x * (factor w k x).conjTranspose := by
  ext i j
  simp only [gram, factor, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
    star_trivial, dot_eq h, Int.cast_sum, Int.cast_mul, Finset.sum_range]

theorem positive {ι : Type} (h : k * (2 ^ w) ^ 2 < 2 ^ b) (x : ι → ℕ) :
    (gram w b k x).PosSemidef := by
  rw [gram_eq h]
  exact Matrix.posSemidef_self_mul_conjTranspose _

/-- A tested correlation matrix need only be positive on the chosen columns. -/
theorem pairing {ι : Type} [Fintype ι] (h : k * (2 ^ w) ^ 2 < 2 ^ b)
    (x : ι → ℕ) (M : Matrix ι ι ℝ)
    (hm : ∀ c : Fin k, 0 ≤ ∑ i, ∑ j, factor w k x i c * M i j * factor w k x j c) :
    0 ≤ ∑ i, ∑ j, gram w b k x i j * M i j := by
  rw [gram_eq h]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, Finset.sum_mul]
  simp_rw [Finset.sum_comm (s := (Finset.univ : Finset ι))
    (t := (Finset.univ : Finset (Fin k)))]
  apply Finset.sum_nonneg
  intro c _
  apply le_trans (hm c)
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => le_of_eq (by ring)

def squareDot (w k x y : ℕ) : ℕ :=
  (∑ i ∈ Finset.range k, entry w x i * entry w y i).natAbs ^ 2

theorem squareDot_comm (w k x y : ℕ) : squareDot w k x y = squareDot w k y x := by
  simp only [squareDot, mul_comm]

theorem rowSq_eq (h : k * (2 ^ w) ^ 2 < 2 ^ b) (x : ℕ) (l : List ℕ) :
    rowSq w b k (unpack w b x k) (l.map fun i => unpack w b i k) =
      (l.map (squareDot w k x)).sum := by
  induction l with
  | nil => rfl
  | cons y l ih => rw [List.map_cons, rowSq, dot_eq h, ih, List.map_cons, List.sum_cons]; rfl

theorem score_eq (h : k * (2 ^ w) ^ 2 < 2 ^ b) (l : List ℕ) :
    score w b k l = (l.map fun x => (l.map (squareDot w k x)).sum).sum := by
  unfold score
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [List.map_cons, frobenius, dot_eq h, ih, rowSq_eq h, List.map_cons, List.sum_cons]
    simp only [List.map_cons, List.sum_cons, List.sum_map_add,
      show ∀ x, squareDot w k x y = squareDot w k y x from fun x => squareDot_comm _ _ x y]
    unfold squareDot
    ring

end Gram

end SquareBand
