module

public import XXZ.FacetBoard

/-!
# From a fully tiled test to a joint bound on any selected blocks
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Facet

open Finset Matrix NormedSpace Mirror
open scoped Matrix.Norms.Operator

variable {t K h β a c C ρ : ℝ} {L R : ℕ}

variable {X I : Type} [Fintype X] [Fintype I] {d : Cut X I} {A B F G : Op X} {P Q : Op I}

variable {Y Z V : Type} [Fintype Z] {m n r : ℕ}

def event (w : Z → ℝ) (p : Z → Prop) := ∑ z, if p z then w z else 0

theorem wins (w : Z → ℝ) (s : ℝ) (E : Grid m n r → Z → Prop) (a : Grid m n r → Bool) :
    score w (wager s E) a = event w (happens E a) *
      Real.exp (s*(univ.filter (fun i => a i = true)).card) := by
  simp only [score,patch_wager,event,Finset.sum_mul,mul_ite,ite_mul,mul_zero,zero_mul]

theorem wins_some (w : Z → ℝ) (s : ℝ) (E : Grid m n r → Z → Prop) (A : Finset (Grid m n r)) :
    score w (wager s E) (fun i => decide (i ∈ A)) = event w (fun z => ∀ i ∈ A, E i z) *
      Real.exp (s*A.card) := by
  rw [wins]
  simp [event,happens]

theorem wins_all (w : Z → ℝ) (s : ℝ) (E : Grid m n r → Z → Prop) :
    score w (wager s E) (fun _ => true) = event w (fun z => ∀ i, E i z) *
      Real.exp (s * Fintype.card (Grid m n r)) := by
  rw [wins]
  simp [event,happens]

variable [NeZero m] [NeZero n] [NeZero r]
variable {hm : Even m} {hn : Even n} {hr : Even r}

theorem chess {s : ℝ} {w : Z → ℝ} {E : Grid m n r → Z → Prop}
    (ht : Tiles hm hn hr (score w (wager s E)))
    (hall : event w (fun z => ∀ i, E i z) ≤
      (∑ z, w z) * Real.exp (-(s * Fintype.card (Grid m n r)))) (A : Finset (Grid m n r)) :
    event w (fun z => ∀ i ∈ A, E i z) ≤ (∑ z, w z) * Real.exp (-(s*A.card)) := by
  have he (b : Bool) : score w (wager s E) (fun _ => b) ≤ ∑ z, w z := by
    cases b
    · simp [score,patch,wager]
    rw [wins_all,← le_div_iff₀ (Real.exp_pos _),div_eq_mul_inv,← Real.exp_neg]
    exact hall
  rw [Real.exp_neg,← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _),← wins_some]
  exact ht.bound _ he _

omit [NeZero m] [NeZero n] [NeZero r] in
theorem wagers_balance [Fintype V] (q : Face (Grid m n r)) (p : V × V ≃ Z)
    {w : Z → ℝ} (hw : split p w)
    (E : Grid m n r → Z → Prop) (G : q.Half → V → Prop)
    (hf : ∀ (i : q.Half) (x y : V), (E i.val (p (x,y)) ↔ G i x) ∧
      (E (q.rev i.val) (p (x,y)) ↔ G i y)) (s : ℝ) :
    Balanced q (score w (wager s E)) := by
  refine Fits.balance (G:=fun i b x => if b then if G i x then Real.exp s else 0 else 1) ?_ hw
  intro i c x y
  simp only [wager,(hf i x y).1,(hf i x y).2,and_self]

end XY.Square.Facet
