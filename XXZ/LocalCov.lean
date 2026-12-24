module

public import XXZ.SpectralBound

/-!
# Controlling the covariance of slopes on overlapping finite supports
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Upper


open Finset

variable {X : Type} [Fintype X] {ψ : Wave X} {A B T : Op X} {m n : ℝ}
    {s u : Finset X}

/-- An operator built from signed ladders in s with total coefficient norm at most m. -/
def SlopeSupport (s : Finset X) (m : ℝ) (A : Op X) :=
  ∀ (F : Op X →ₗ[ℂ] ℂ) (C : ℝ), 0 ≤ C → (∀ i ∈ s, ∀ b, ‖F (signed i b)‖ ≤ C) → ‖F A‖ ≤ m*C

omit [Fintype X] in
theorem SlopeSupport.zero (s : Finset X) : SlopeSupport s 0 0 := by
  intro F C _ _
  simp

omit [Fintype X] in
theorem SlopeSupport.sum (ha : SlopeSupport s m A) (hb : SlopeSupport s n B) : SlopeSupport s (m+n) (A+B) := by
  intro F C h k
  rw [map_add,add_mul]
  exact (norm_add_le ..).trans (add_le_add (ha F C h k) (hb F C h k))

omit [Fintype X] in
theorem SlopeSupport.weaken (ha : SlopeSupport s m A) (hs : s ⊆ u) (hm : m ≤ n) : SlopeSupport u n A := by
  intro F C h k
  exact (ha F C h (fun i hi => k i (hs hi))).trans (mul_le_mul_of_nonneg_right hm h)

omit [Fintype X] in
theorem SlopeSupport.signed {i : X} (hi : i ∈ s) (b : Bool) (z : ℂ) (hz : ‖z‖ ≤ m) :
    SlopeSupport s m (z • signed i b) := by
  intro F C h k
  rw [map_smul,smul_eq_mul,norm_mul]
  exact mul_le_mul hz (k i hi b) (norm_nonneg _) ((norm_nonneg _).trans hz)

def covL (ψ : Wave X) (T B : Op X) : Op X →ₗ[ℂ] ℂ where
  toFun A := cov ψ T A B
  map_add' A A' := cov_add_left ..
  map_smul' c A := by simpa using cov_smul ψ T A B c 1

def covR (ψ : Wave X) (T A : Op X) : Op X →ₗ[ℂ] ℂ where
  toFun B := cov ψ T A B
  map_add' B B' := cov_add_right ..
  map_smul' c B := by simpa using cov_smul ψ T A B 1 c

theorem corrY_symm (ht : Flow ψ T) (i j : X) : corrY ψ T i j = corrY ψ T j i := by
  have he := cov_flip ht (skew i) (skew j)
  rw [skew_adj,skew_adj,← neg_one_smul ℂ (skew j),← neg_one_smul ℂ (skew i),
    cov_smul,neg_one_mul,neg_neg,one_mul] at he
  simpa only [corrY,Complex.conj_re] using congrArg Complex.re he

def major (ψ : Wave X) (T : Op X) (s u : Finset X) :=
  ∑ i ∈ s, ∑ j ∈ u, corrY ψ T i j

theorem major_symm (ht : Flow ψ T) (s u : Finset X) :
    major ψ T s u = major ψ T u s := by
  unfold major
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => corrY_symm ht ..

theorem major_nonneg (h : Law ψ) (hr : Plain ψ) (ht : Flow ψ T) (s u : Finset X) :
    0 ≤ major ψ T s u :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => corrY_nonneg h hr ht ..

theorem local_cov (h : Law ψ) (hr : Plain ψ) (ht : Flow ψ T)
    (ha : SlopeSupport s m A) (hb : SlopeSupport u m B) (hm : 0 ≤ m) :
    ‖cov ψ T A B‖ ≤ m^2 * major ψ T s u := by
  have hp := major_nonneg h hr ht s u
  rw [sq,mul_assoc]
  apply ha (covL ψ T B) _ (mul_nonneg hm hp)
  intro i hi b
  apply hb (covR ψ T (signed i b)) _ hp
  intro j hj c
  exact (cov_le h hr ht i j b c).trans
    ((single_le_sum (f := fun j => corrY ψ T i j) (fun _ _ => corrY_nonneg h hr ht ..) hj).trans
      (single_le_sum (f := fun i => ∑ j ∈ u, corrY ψ T i j)
        (fun _ _ => sum_nonneg fun _ _ => corrY_nonneg h hr ht ..) hi))

end XY.Square.Upper
