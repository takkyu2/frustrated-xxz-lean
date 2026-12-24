module

public import XXZ.Schedule

/-!
# Evaluation at one and two slots of a time-ordered product
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Upper


open Finset Function

variable {ι X : Type} [DecidableEq ι] [Fintype X] {ψ : Wave X}
  {T : Op X} {τ : ι → ℕ} {p q : ℕ} {s : Finset ι} {U : (ι → Op X) → Op X}
  {i j : ι}

theorem Flow.trim (ht : Flow ψ T) (m n : ℕ) (A : Op X) :
    ev ψ (T^m * A * T^n) = ev ψ A := by rw [(ht.pow n).right,(ht.pow m).left]

namespace Schedule

variable (h : Schedule T τ p q s U)
include h

theorem idle_ev (ht : Flow ψ T) (hu : mass ψ = 1) : ev ψ (U (fun _ => 1)) = 1 := by
  rw [h.idle,← br_ev,(ht.pow _).fixes,br_self,hu,Complex.ofReal_one]

theorem single (hi : i ∈ s) (A : Op X) :
    U (update (fun _ => 1) i A) = T^(τ i-p)*A*T^(q-τ i) := by
  induction h with
  | wait => simp at hi
  | slot => obtain rfl := mem_singleton.mp hi; simp
  | @join l m r a b V W hv hw hd ih ik =>
    dsimp only
    rcases mem_union.mp hi with hi|hi
    · have ha := (hv.timed.2 i hi).2
      have hb := hw.timed.1
      rw [ih hi,hw.skip (disjoint_left.mp hd hi),hw.idle,mul_assoc (_ * A),← pow_add,
        show m-τ i + (r-m) = r-τ i by omega]
    · have ha := (hw.timed.2 i hi).1
      have hb := hv.timed.1
      rw [ik hi,hv.skip (disjoint_right.mp hd hi),hv.idle,← mul_assoc,← mul_assoc,← pow_add,
        show m-l + (τ i-m) = τ i-l by omega]

theorem single_ev (ht : Flow ψ T) (hi : i ∈ s) (A : Op X) :
    ev ψ (U (update (fun _ => 1) i A)) = ev ψ A := by rw [h.single hi,ht.trim]

omit h in
theorem bridge (ht : Flow ψ T) (A B : Op X) (l m r a b : ℕ) (ha : a ≤ m) (hb : m ≤ b) :
    ev ψ (T^(a-l)*A*T^(m-a) * (T^(b-m)*B*T^(r-b))) =
    ev ψ (A * T^Nat.dist a b * B) := by
  rw [Nat.dist_eq_sub_of_le (ha.trans hb),← mul_assoc,(ht.pow _).right]
  rw [mul_assoc _ (T^(m-a)),mul_assoc, (ht.pow _).left]
  simp only [← mul_assoc,← pow_add,show m-a+(b-m) = b-a by omega]

theorem double_ev (ht : Flow ψ T) (hi : i ∈ s) (hj : j ∈ s) (hne : i ≠ j) (A B : Op X) :
    let z := ev ψ (U (update (update (fun _ => 1) i A) j B))
    z = ev ψ (A * T^Nat.dist (τ i) (τ j) * B) ∨ z = ev ψ (B * T^Nat.dist (τ j) (τ i) * A) := by
  induction h with
  | wait => simp at hi
  | slot => simp at hi hj; exact (hne (hi.trans hj.symm)).elim
  | @join l m r a b V W hv hw hd ih ik =>
    dsimp only
    rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
    · rw [hw.skip (disjoint_left.mp hd hj),hw.skip (disjoint_left.mp hd hi),hw.idle,(ht.pow _).right]
      exact ih hi hj
    · left
      rw [hv.skip (disjoint_right.mp hd hj),hv.single hi,
        update_comm hne,hw.skip (disjoint_left.mp hd hi),hw.single hj]
      exact bridge ht A B l m r _ _ (hv.timed.2 i hi).2 (hw.timed.2 j hj).1
    · right
      rw [hw.skip (disjoint_left.mp hd hj),hw.single hi,
        update_comm hne,hv.skip (disjoint_right.mp hd hi),hv.single hj]
      exact bridge ht B A l m r _ _ (hv.timed.2 j hj).2 (hw.timed.2 i hi).1
    · rw [hv.skip (disjoint_right.mp hd hj),hv.skip (disjoint_right.mp hd hi),hv.idle,(ht.pow _).left]
      exact ik hi hj

end Schedule

end XY.Square.Upper
