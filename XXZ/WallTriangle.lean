module

public import XXZ.WallShift

/-!
# The wall transformation preserves a lower cutoff on the number of walls
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls

open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator symmDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem field_strict (v : Coeff ι) (F G : Index ι) (hle : G.card ≤ F.card) :
    field v F G = 0 := by
  rw [field,locals,Matrix.sum_apply]
  apply sum_eq_zero
  intro A _
  rw [Matrix.smul_apply,create,of_apply]
  split_ifs with h
  · rw [← h.2,card_union_of_disjoint h.1] at hle
    rw [show A.card = 0 by omega]
    simp
  · simp

theorem pow_strict {A : Mat ι}
    (hh : ∀ F G, G.card ≤ F.card → A F G = 0) (n : ℕ) (F G : Index ι)
    (hle : G.card ≤ F.card) : (A^(n+1)) F G = 0 := by
  induction n generalizing F G with
  | zero => simpa using hh F G hle
  | succ n ih =>
    rw [pow_succ,Matrix.mul_apply]
    apply sum_eq_zero
    intro H _
    rcases le_total H.card F.card with h|h
    · rw [ih _ _ h,zero_mul]
    · rw [hh _ _ (hle.trans h),mul_zero]

theorem exp_strict {A : Mat ι}
    (hh : ∀ F G, G.card ≤ F.card → A F G = 0) (F G : Index ι)
    (hle : G.card ≤ F.card) :
    exp A F G = (1 : Mat ι) F G := by
  have hs := (entryLinearMap ℂ ℂ F G).toContinuousLinearMap.hasSum
    (exp_series_hasSum_exp' (𝕂 := ℝ) A)
  refine hs.unique ?_
  refine (hasSum_ite_eq (0:ℕ) ((1:Mat ι) F G)).congr_fun ?_
  intro n
  change (((n.factorial:ℝ)⁻¹) • A^n) F G = (if n = 0 then _ else (0:ℂ))
  cases n with
  | zero => simp
  | succ n => simp [Matrix.smul_apply,pow_strict hh n _ _ hle]

def Above (x : Coeff ι) (a : ℝ) : Prop := ∀ F, x F ≠ 0 → a ≤ F.card

theorem Above.transformed {x : Coeff ι} {a : ℝ} (hx : Above x a) (v : Coeff ι) :
    Above (x ᵥ* exp (-field v)) a := by
  intro G hg
  by_contra! h
  apply hg
  rw [vecMul_apply,dotProduct]
  apply sum_eq_zero
  intro F _
  rw [col_apply]
  by_cases ht : x F = 0
  · simp [ht]
  have hd : G.card < F.card := by exact_mod_cast h.trans_le (hx F ht)
  have hz (B C : Index ι) (hle : C.card ≤ B.card) : (-field v) B C = 0 := by
    rw [Matrix.neg_apply,field_strict _ _ _ hle,neg_zero]
  have hn : F ≠ G := fun hf => hd.ne (congrArg card hf.symm)
  rw [exp_strict hz F G hd.le,Matrix.one_apply,ite_eq_right hn,mul_zero]

theorem shifted_vacuum {D : ι → Index ι} {h t : ℝ} {v : Coeff ι}
    (hh : 0 < h) (hf : update D (t/h) v = v) (F : Index ι) :
    (exp (field v) * wallH D h t) ∅ F = (-(h:ℂ) * v ∅) * exp (field v) ∅ F := by
  have he : shifted D h t v * exp (field v) = exp (field v) * wallH D h t := by
    rw [shifted,changeBase,mul_assoc,show exp (-field v) * exp (field v) = 1 by
      simpa using cancel (-field v),mul_one]
  rw [← he,Matrix.mul_apply]
  simp [vacuum hh hf]

end XY.Square.Walls
