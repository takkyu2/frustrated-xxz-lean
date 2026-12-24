module

public import J1J2.FoldMatrix

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Fold

open Sector Diag

variable {α β : Type} {P : α → Prop} {Q : β → Prop} {ε : ℝ}

variable {n : ℕ} {l : List (Link n)} {σ τ : Spin n} {u : ℤ}

def turn (σ : Spin n) : Spin n := fun i => !(σ i)

theorem turn_invol : Function.Involutive (turn (n:=n)) := by
  intro i
  funext j
  simp only [turn,Bool.not_not]

theorem turn_charge (σ : Spin n) : charge (turn σ) + charge σ = n := by
  rw [charge,charge,← sum_add_distrib]
  have ht (i : Fin n) : (turn σ i).toNat + (σ i).toNat = 1 := by
    unfold turn
    cases σ i <;> decide
  simp [ht]

theorem turn_fixed (l : List (Link n)) (u : ℤ) (σ τ : Spin n) :
    kernel l u (turn σ) (turn τ) = kernel l u σ τ := by
  have hf (a : Link n) : turn τ = Diag.flip a.x a.y (turn σ) ↔ τ = Diag.flip a.x a.y σ :=
    turn_invol.injective.eq_iff
  have he (a : Link n) : localTerm (turn σ) (turn τ) a = localTerm σ τ a := by
    have hp : turn σ a.x = turn σ a.y ↔ σ a.x = σ a.y := by simp [turn]
    simp only [localTerm,turn_invol.injective.eq_iff,hp,hf]
  simp only [kernel,turn_invol.injective.eq_iff,funext he]

theorem turn_inv (l : List (Link n)) (u : ℤ) : Invariant (kernel l u) turn := by
  intro i j
  simpa only [turn_invol j] using turn_fixed l u i (turn j)

theorem local_symm (σ τ : Spin n) (a : Link n) :
    localTerm σ τ a = localTerm τ σ a := by
  have hf (ρ : Spin n) : Diag.flip a.x a.y (Diag.flip a.x a.y ρ) = ρ := by
    funext i
    change ρ (Equiv.swap a.x a.y (Equiv.swap a.x a.y i)) = _
    simp
  by_cases h : σ = τ
  · rw [h]
  by_cases e : τ = Diag.flip a.x a.y σ
  · have he : τ a.x = τ a.y ↔ σ a.x = σ a.y := by
      rw [e]
      change σ (Equiv.swap a.x a.y a.x) = σ (Equiv.swap a.x a.y a.y) ↔ _
      rw [Equiv.swap_apply_left,Equiv.swap_apply_right,eq_comm]
    have hb : σ = Diag.flip a.x a.y τ := by rw [e,hf]
    simp only [localTerm,ite_eq_right h,ite_eq_right (Ne.symm h),he,ite_eq_left hb,ite_eq_left e]
  have hd : σ ≠ Diag.flip a.x a.y τ := fun h' => e (by rw [h',hf])
  simp [localTerm,h,Ne.symm h,e,hd]

theorem kernel_symm (l : List (Link n)) (u : ℤ) (σ τ : Spin n) :
    kernel l u σ τ = kernel l u τ σ := by
  unfold kernel
  rw [funext (local_symm σ τ)]
  by_cases h : σ = τ
  · rw [h]
  simp [h,Ne.symm h]

theorem all_charges (he : 0 ≤ ε)
    (h : ∀ k ≤ n/2, Close (fun σ => charge σ = k) (kernel l u) ε) :
    Close (fun _ => True) (kernel l u) ε := by
  refine Close.partition he n charge (fun i _ => charge_bound i)
    (fun _ _ _ _ hx => kernel_separate _ _ hx) ?_
  intro k hk
  simp only [true_and]
  by_cases ht : k ≤ n/2
  · exact h k ht
  apply (h (n-k) (by omega)).pull he (fun _ => 1) turn
  · intro i hi _
    have := turn_charge i
    omega
  · simp
  intro i j _ _
  rw [turn_fixed,one_mul,one_mul]

end Fold
end FrustratedXXZ
