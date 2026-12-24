module

public import XXZ.WallPlateau
public import XXZ.CircuitExp

/-!
# Nonnegative powers of the two transfer matrices before conjugation
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls

open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator symmDiff

variable {L : ℕ} {K h t μ b : ℝ} {σ τ : Config (Site L)} {ψ : Wave (Site L)}

open scoped ComplexOrder

def physical (t K q : ℝ) (L : ℕ) : Op (Site L) :=
  (q:ℂ) • (1 : Op (Site L)) - center t K L

def enlarged (t K q : ℝ) (L : ℕ) : Mat (Edge L) :=
  (q:ℂ) • (1 : Mat (Edge L)) - wallH boundary (K/2) t

def Good {I : Type} (A : Matrix I I ℂ) : Prop := ∀ i j, 0 ≤ A i j

theorem Good.pow {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℂ} (ha : Good A)
    (n : ℕ) : Good (A^n) := by
  induction n with
  | zero =>
    intro i j
    rw [pow_zero,Matrix.one_apply]
    split <;> simp
  | succ n ih =>
    intro i j
    rw [pow_succ,Matrix.mul_apply]
    exact sum_nonneg (fun k _ => mul_nonneg (ih i k) (ha k j))

theorem good_diag {I : Type} [DecidableEq I] {q : ℝ} {a : I → ℝ}
    (ha : ∀ i, a i ≤ q) :
    Good ((q:ℂ) • (1 : Matrix I I ℂ) - diagonal (fun i => (a i:ℂ))) := by
  intro i j
  by_cases h : i = j
  · subst j
    simp [Matrix.sub_apply,Matrix.smul_apply,sub_nonneg,ha]
  · simp [Matrix.sub_apply,Matrix.smul_apply,h]

theorem good_sum {I : Type} [DecidableEq I] {q : ℝ} {a : I → ℝ}
    {A : Edge L → Matrix I I ℂ} (ha : ∀ i, a i ≤ q) (ht : 0 < t) (hm : ∀ e, Good (A e)) :
    Good ((q:ℂ) • (1 : Matrix I I ℂ) - (diagonal (fun i => (a i:ℂ)) - (t:ℂ) • ∑ e, A e)) := by
  rw [sub_sub_eq_add_sub,add_sub_right_comm]
  intro i j
  rw [Matrix.add_apply,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul]
  exact add_nonneg (good_diag ha i j)
    (mul_nonneg (by exact_mod_cast ht.le) (sum_nonneg fun e _ => hm e i j))

theorem good_physical {q : ℝ} (ht : 0 < t) (hk : 0 < K/2)
    (hq : K/2 * Fintype.card (Edge L) ≤ q) : Good (physical t K q L) := by
  rw [physical,center_eq]
  refine good_sum (fun i => ?_) ht ?_
  · exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_univ _)) hk.le).trans hq
  · intro e i j
    rw [rotate,of_apply]
    split <;> simp

theorem good_enlarged {q : ℝ} (ht : 0 < t) (hk : 0 < K/2)
    (hq : K/2 * Fintype.card (Edge L) ≤ q) : Good (enlarged t K q L) := by
  have he : ((K/2:ℝ):ℂ) • size (Edge L) =
      diagonal (fun F : Index (Edge L) => ((K/2 * F.card : ℝ):ℂ)) := by
    ext F G
    by_cases h : F = G <;> simp [Matrix.smul_apply,size,h]
  rw [enlarged,wallH,he]
  refine good_sum (fun i => ?_) ht ?_
  · exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_univ _)) hk.le).trans hq
  · intro e i j
    rw [flip,of_apply]
    split <;> simp

theorem inter_power (t K q : ℝ) (n : ℕ) (y : Coeff (Edge L)) :
    (physical t K q L)^n *ᵥ (link L *ᵥ y) = link L *ᵥ ((enlarged t K q L)^n *ᵥ y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',pow_succ',← mulVec_mulVec,← mulVec_mulVec,ih]
    simp only [physical,enlarged,sub_mulVec,smul_mulVec,one_mulVec,intertwine,mulVec_sub,mulVec_smul]

end XY.Square.Walls
