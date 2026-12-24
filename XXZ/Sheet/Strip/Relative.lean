module

public import XXZ.Sheet.Strip.Column

/-!
# Exact row tests for a nearly isometric tensor

The second test is relative to the prescribed output density. Rounding a
square root down only strengthens its hypothesis. All tests can be written
as rational inequalities, including the uniform amplitude scale.
-/
@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate

namespace SquareBand

namespace Strip

open Matrix Finset
open scoped MatrixOrder

variable {d f : Type} [Fintype d] [Fintype f] [DecidableEq d]

omit [DecidableEq d] in
theorem gram_positive (t : f → Mat d) : (gram t).PosSemidef := by
  rw [← nonneg_iff_posSemidef, gram]
  exact sum_nonneg fun i _ => (posSemidef_self_mul_conjTranspose _).nonneg

omit [DecidableEq d] in
theorem push_positive (t : f → Mat d) {ρ : Mat d} (hρ : ρ.PosSemidef) :
    (push t ρ).PosSemidef := by
  rw [← nonneg_iff_posSemidef, push]
  exact sum_nonneg fun i _ => (hρ.conjTranspose_mul_mul_same _).nonneg

theorem relative {A : Mat d} (ha : A.IsHermitian) {ε : ℝ} (he : 0 ≤ ε)
    {p r : d → ℝ} (hr : ∀ i, 0 < r i) (hp : ∀ i, r i ^ 2 ≤ p i)
    (h : ∀ i, ∑ j, |A i j| / (r i * r j) ≤ ε) :
    (ε • diagonal p - A).PosSemidef := by
  let D := diagonal r
  let V := diagonal (fun i => (r i)⁻¹)
  have hd : Dᴴ = D := by simp [D]
  have hv : Vᴴ = V := by simp [V]
  have hn : D * V = 1 := by
    ext i j
    by_cases hh : i = j
    · subst j
      simp [D,V,(hr i).ne']
    · simp [D,V,hh]
  have hn' : V * D = 1 := by
    have ht := congrArg Matrix.conjTranspose hn
    rwa [conjTranspose_mul, hd, hv, conjTranspose_one] at ht
  have ht : (V * A * V).IsHermitian := by
    rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, hv, ha.eq, Matrix.mul_assoc]
  have hrow (i : d) : ∑ j, |(V * A * V) i j| ≤ ε := by
    apply le_trans _ (h i)
    apply sum_le_sum
    intro j _
    rw [mul_diagonal, diagonal_mul, abs_mul, abs_mul, abs_inv, abs_inv,
      abs_of_pos (hr i), abs_of_pos (hr j), div_eq_mul_inv, mul_inv]
    exact le_of_eq (by ring)
  have hb := (Reflection.row_upper ht hrow).mul_mul_conjTranspose_same D
  rw [hd, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
    ← Matrix.mul_assoc D (V * A), ← Matrix.mul_assoc D V, hn, Matrix.one_mul,
    Matrix.mul_assoc A V, hn', Matrix.mul_one] at hb
  have hc : (diagonal p - D * D).PosSemidef := by
    have hx : diagonal p - D * D = diagonal (fun i => p i - r i ^ 2) := by
      ext i j
      by_cases hh : i = j
      · subst j
        simp [D,sq]
      · simp [D,hh]
    rw [hx]
    exact PosSemidef.diagonal (fun i => sub_nonneg.mpr (hp i))
  convert (hc.smul he).add hb using 1
  rw [smul_sub]
  abel

omit [Fintype d] [DecidableEq d] in
theorem shrink {σ A : Mat d} (hs : σ.PosSemidef) {e s : ℝ}
    (ha : (e • σ - (A - σ)).PosSemidef) (h : s^2 * (1 + e) ≤ 1) :
    (σ - s^2 • A).PosSemidef := by
  have h₁ := hs.smul (sub_nonneg.mpr h)
  convert (ha.smul (sq_nonneg s)).add h₁ using 1
  simp only [smul_sub, smul_smul, sub_smul, one_smul, mul_add, mul_one, add_smul]
  abel

theorem gram_shrink {A : Mat d} (ha : A.IsHermitian) {e s : ℝ}
    (h : ∀ i, ∑ j, |(A - 1) i j| ≤ e) (hs : s^2 * (1 + e) ≤ 1) :
    (1 - s^2 • A).PosSemidef := by
  apply shrink (show (1 : Mat d).PosSemidef from nonneg_iff_posSemidef.mp zero_le_one) _ hs
  exact Reflection.row_upper (ha.sub isHermitian_one) h

theorem gram_loss {A : Mat d} (ha : A.IsHermitian) {e : ℝ}
    (h : ∀ i, ∑ j, |(A - 1) i j| ≤ e) (s : ℝ) :
    (s^2 • A - (s^2 * (1 - e)) • (1 : Mat d)).PosSemidef := by
  have hr (i : d) : ∑ j, |(1 - A) i j| ≤ e := by
    rw [← neg_sub A]
    simpa only [Matrix.neg_apply, abs_neg] using h i
  have hb := Reflection.row_upper (isHermitian_one.sub ha) hr
  convert hb.smul (sq_nonneg s) using 1
  rw [← smul_smul, sub_smul, one_smul]
  simp only [smul_sub]
  abel

end Strip

end SquareBand
