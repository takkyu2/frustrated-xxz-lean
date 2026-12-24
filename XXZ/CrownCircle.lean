module

public import XXZ.CrownRatio
public import XXZ.Gate

/-!
# An ordered product around a discrete time circle
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Crown

open Walls Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator

variable {t K h β a c C ρ : ℝ} {L R : ℕ}

variable {σ τ : Config (Site L)} {e : Edge L}


variable {X : Type} [Fintype X]

def line (A : Op X) (i j : Config X) {n : ℕ} (w : Fin n → Config X) :=
  ∏ k : Fin (n+1), A (Fin.cons (α := fun _ => Config X) i w k)
    (Fin.snoc (α := fun _ => Config X) w j k)

theorem line_sum (A : Op X) (i j : Config X) (n : ℕ) :
    (A^(n+1)) i j = ∑ w : Fin n → Config X, line A i j w := by
  induction n generalizing i with
  | zero =>
    simp [line]
    exact congrArg (A i) (Fin.snoc_last (α:=fun _ : Fin 1 => Config X) j default).symm
  | succ n ih =>
    rw [pow_succ',Matrix.mul_apply,
      ← (Fin.consEquiv (fun _ : Fin (n+1) => Config X)).sum_comp,Fintype.sum_prod_type]
    simp only [ih,Finset.mul_sum,Fin.consEquiv_apply]
    refine sum_congr rfl fun x _ => sum_congr rfl fun w _ => ?_
    rw [line,line,Fin.prod_univ_succ (n:=n+1)]
    rw [← Fin.cons_snoc_eq_snoc_cons]
    simp

theorem circle (A : Op X) (d : Config X → ℂ) (n : ℕ) :
    ∑ σ : Config X, (A^(n+1)) σ σ * d σ =
      ∑ w : Fin (n+1) → Config X, (∏ i, A (w i) (w (i+1))) * d (w 0) := by
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Config X)).sum_comp,Fintype.sum_prod_type]
  simp only [line_sum,Finset.sum_mul,Fin.consEquiv_apply,Fin.cons_zero]
  refine sum_congr rfl fun σ _ => sum_congr rfl fun w _ => ?_
  refine congrArg (· * d σ) (prod_congr rfl fun i _ => ?_)
  induction i using Fin.lastCases with
  | last => simp
  | cast i => simp [Fin.coeSucc_eq_succ]

end XY.Square.Crown
