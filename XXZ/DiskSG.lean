module

public import XXZ.Fuse

/-!
# Disk-stable matrices form a closed semigroup
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Disk

open Finset

variable {X : Type} [Fintype X]

def fromLeft (A : Op X) (x : X → ℂ) (τ : Config X) := ∑ σ, A σ τ * mono x σ
def fromRight (B : Op X) (y : X → ℂ) (σ : Config X) := ∑ τ, B σ τ * mono y τ

theorem symbol_left (A : Op X) (x y : X → ℂ) :
    symbol A x y = ∑ τ, fromLeft A x τ * mono y τ := by
  simp only [symbol,fromLeft,sum_mul,mul_assoc]
  exact sum_comm

theorem symbol_right (A : Op X) (x y : X → ℂ) :
    symbol A x y = ∑ σ, fromRight A y σ * mono x σ := by
  simp only [symbol,fromRight,sum_mul]
  exact sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => by ring

def middle (A B : Op X) (x y : X → ℂ) : Op X :=
  Matrix.of fun σ τ => fromLeft A x σ * fromRight B y τ

theorem middle_symbol (A B : Op X) (x y u v : X → ℂ) :
    symbol (middle A B x y) u v = symbol A x u * symbol B v y := by
  rw [symbol_left A,symbol_right B]
  rw [sum_mul]
  simp only [symbol,middle,Matrix.of_apply,mul_sum]
  exact sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => by ring

variable [DecidableEq X]

def diag (r : X → ℂ) : Op X := Matrix.diagonal (mono r)

omit [DecidableEq X] in
theorem connect (A B : Op X) (x y r : X → ℂ) :
    symbol (A * diag r * B) x y = fuse (middle A B x y) r := by
  rw [symbol_right]
  have he (i j : Config X) : (A * diag r * B) i j = ∑ k, A i k * mono r k * B k j := by
    rw [Matrix.mul_apply]
    simp only [diag,Matrix.mul_diagonal]
  simp only [fromRight,he,sum_mul]
  calc
    _ = ∑ σ, ∑ τ, ∑ k, (A σ k * mono r k * B k τ * mono y τ * mono x σ) := by rfl
    _ = ∑ σ, ∑ k, ∑ τ, (A σ k * mono r k * B k τ * mono y τ * mono x σ) :=
      sum_congr rfl fun _ _ => sum_comm
    _ = _ := by
      rw [sum_comm]
      simp only [fuse,middle,Matrix.of_apply,fromLeft,fromRight,sum_mul]
      simp only [mul_sum,sum_mul]
      refine sum_congr rfl fun k _ => sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => ?_
      ring

omit [DecidableEq X] in
theorem Stable.join {A B : Op X} (ha : Stable A) (hb : Stable B) {r : X → ℂ} (hr : Inside r) :
    Stable (A * diag r * B) := by
  rcases ha with ha|ha
  · rcases hb with hb|hb
    · left
      intro x y hx hy
      rw [connect]
      apply NZ.fuse_ne _ hr
      intro u v hu hv
      rw [middle_symbol]
      exact mul_ne_zero (ha x u hx hu) (hb v y hv hy)
    · right
      intro x y hx hy
      rw [connect]
      refine (fuse_iff _ _ (p := True) hr ?_).mpr trivial
      intro u v hu hv
      simp only [middle_symbol,hb _ _ hv hy,mul_zero]
  · right
    intro x y hx hy
    rw [connect]
    refine (fuse_iff _ _ (p := True) hr ?_).mpr trivial
    intro u v hu hv
    simp only [middle_symbol,ha _ _ hx hu,zero_mul]

omit [DecidableEq X] in
theorem continuous_diag : Continuous (diag (X := X)) := by
  unfold diag mono leg
  apply continuous_matrix
  intro σ τ
  by_cases he : σ = τ
  · subst τ
    simp only [Matrix.diagonal_apply_eq]
    apply continuous_finsetProd
    intro i _
    cases σ i <;> simp <;> fun_prop
  simp [Matrix.diagonal_apply_ne _ he]; exact continuous_const

omit [DecidableEq X] in
@[simp] theorem diag_one : diag (fun _ : X => 1) = 1 := by
  ext σ τ
  by_cases he : σ = τ
  · subst τ; simp [diag,mono,leg]
  simp [diag,he]

theorem Stable.mul {A B : Op X} (ha : Stable A) (hb : Stable B) : Stable (A * B) := by
  let r (t : ℝ) (_ : X) := (t:ℂ)
  have hh : ∀ᶠ t : ℝ in 𝓝[<] 1, Inside (r t) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (lt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with t ht ht' i
    change t < 1 at ht
    change 0 < t at ht'
    simpa [r,abs_of_pos ht'] using ht
  have hc : Continuous (fun t => A * diag (r t) * B) :=
    (continuous_const.mul (continuous_diag.comp (by unfold r; fun_prop))).mul continuous_const
  have ht := hc.continuousWithinAt (x := 1) (s := Set.Iio 1)
  have hs := stable_limit (hh.mono fun t h => ha.join hb h) ht
  simpa [r] using hs

omit [DecidableEq X] in
theorem diag_symbol (x y r : X → ℂ) :
    symbol (diag r) x y = ∏ i, (1 + r i * (x i * y i)) := by
  simp [symbol,diag,Matrix.diagonal_apply,ite_mul]
  simp only [mono,← prod_mul_distrib]
  erw [← Fintype.prod_sum (fun i : X => fun b : Bool => leg (r i) b * (leg (x i) b * leg (y i) b))]
  simp [leg,add_comm]

omit [DecidableEq X] in
theorem diag_nz {r : X → ℂ} (hr : ∀ i, ‖r i‖ ≤ 1) : NZ (diag r) := by
  intro x y hx hy
  rw [diag_symbol]
  apply prod_ne_zero_iff.mpr
  intro i _
  exact linear_ne one_ne_zero (by simpa using hr i) (by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hy i).le).trans_lt (hx i))

omit [DecidableEq X] in
theorem stable_one : Stable (1 : Op X) := by
  rw [← diag_one]
  exact Or.inl (diag_nz (by simp))

theorem Stable.pow {A : Op X} (ha : Stable A) (n : ℕ) : Stable (A^n) := by
  induction n with
  | zero => rw [pow_zero]; exact stable_one
  | succ n ih => rw [pow_succ]; exact ih.mul ha

end XY.Square.Disk
