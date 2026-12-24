module

public import XXZ.FacetAverage

/-!
# Bond-centered reflection on a cyclic array of any even size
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

variable {m : ℕ} [NeZero m]

def turn (u i : Fin m) := u + (-1 - (i-u))
def front (u i : Fin m) := 2*(i-u).val < m

theorem turn_twice (u : Fin m) : Function.Involutive (turn u) := by
  intro i
  unfold turn
  abel

theorem back_val (i : Fin m) : (-1-i).val = m-1-i.val := by
  have ht := i.isLt
  have ha : (-1:Fin m).val = m-1 := by
    cases m with
    | zero => exact Fin.elim0 i
    | succ m =>
      have hx : Fin.last m = -(1:Fin (m+1)) := eq_neg_of_add_eq_zero_left (Fin.last_add_one m)
      rw [← hx,Fin.val_last,Nat.add_sub_cancel]
  rw [Fin.val_sub,ha,show m-i.val+(m-1)=m-1-i.val+m by omega,Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

theorem front_turn (hm : Even m) (u i : Fin m) : front u (turn u i) ↔ ¬front u i := by
  obtain ⟨k,hk⟩ := hm
  rw [front,turn,add_sub_cancel_left,back_val,front]
  have := (i-u).isLt
  omega

def fold (hm : Even m) (u : Fin m) : Face (Fin m) where
  left := front u
  rev := turn u
  inv := turn_twice u
  swap := front_turn hm u

theorem next_val (hm : Even m) : (1:Fin m).val = 1 := by
  have hn := NeZero.pos m
  obtain ⟨k,hk⟩ := hm
  obtain ⟨n,hn⟩ : ∃ n, m = n+2 := ⟨m-2,by omega⟩
  clear hk
  subst m
  exact Fin.val_one n

theorem straddle (hm : Even m) (i : Fin m) (h : ¬(2*i.val < m ↔ 2*(i+1).val < m)) :
    -1-i = i+1 := by
  apply Fin.ext
  obtain ⟨k,hk⟩ := hm
  have hi := i.isLt
  have hv := next_val (show Even m from ⟨k,hk⟩)
  rw [back_val,Fin.val_add,hv]
  rw [Fin.val_add,hv] at h
  by_cases he : i.val+1 < m
  · rw [Nat.mod_eq_of_lt he] at h ⊢
    omega
  rw [show i.val+1=m by omega,Nat.mod_self]
  omega

theorem reverses (hm : Even m) (u : Fin m) : Reverses (fold hm u) := by
  constructor
  · intro i
    change turn u (i+1) + 1 = turn u i
    unfold turn
    abel
  intro i h
  change ¬(front u i ↔ front u (i+1)) at h
  rw [front,front,add_sub_right_comm] at h
  change turn u i = i+1
  rw [turn,straddle hm (i-u) h]
  abel

end XY.Square.Facet
