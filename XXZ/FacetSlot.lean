module

public import XXZ.FacetChance

/-!
# Reflections of equal time or space intervals and their offsets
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

variable {m r N : ℕ} [NeZero m] [NeZero r] [NeZero N] (h : N = m*r)

def slot (h : N = m*r) : Fin m × Fin r ≃ Fin N :=
  finProdFinEquiv.trans (finCongr h.symm)

omit [NeZero m] [NeZero N] [NeZero r] in
theorem slot_val (i : Fin m) (j : Fin r) :
    (slot h (i,j)).val = j.val + r*i.val := by subst N; rfl

omit [NeZero m] [NeZero N] in
theorem slot_add (u i : Fin m) (j : Fin r) :
    slot h (u,0) + slot h (i,j) = slot h (u+i,j) := by
  apply Fin.ext
  rw [Fin.val_add,slot_val,slot_val,slot_val,Fin.val_zero,zero_add,Fin.val_add]
  have hb := (slot h (u+i,j)).isLt
  rw [slot_val,Fin.val_add] at hb
  by_cases he : u.val + i.val < m
  · rw [Nat.mod_eq_of_lt he] at hb ⊢
    rw [show r*u.val + (j.val+r*i.val) = j.val+r*(u.val+i.val) by ring,Nat.mod_eq_of_lt hb]
  have hh : u.val + i.val = u.val+i.val-m+m := by omega
  have hs : (u.val+i.val)%m = u.val+i.val-m := by
    conv_lhs => rw [hh,Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
  rw [hs] at hb ⊢
  have hz : r*u.val + (j.val+r*i.val) = j.val+r*(u.val+i.val-m) + N := by
    rw [h,add_assoc j.val,mul_comm m r,← Nat.mul_add,← hh]
    ring
  rw [hz,Nat.add_mod_right,Nat.mod_eq_of_lt hb]

theorem slot_diff (u i : Fin m) (j : Fin r) :
    slot h (i,j) - slot h (u,0) = slot h (i-u,j) := by
  rw [sub_eq_iff_eq_add',slot_add,add_sub_cancel]

omit [NeZero r] in
theorem slot_back (i : Fin m) (j : Fin r) :
    -1 - slot h (i,j) = slot h (-1-i,Fin.rev j) := by
  apply Fin.ext
  rw [back_val,slot_val,slot_val,back_val,Fin.val_rev]
  have hh : i.val+1+(m-1-i.val) = m := by omega
  have hh' := congrArg (r*·) hh
  simp only [Nat.mul_add,Nat.mul_one] at hh'
  rw [h,mul_comm m]
  omega

theorem slot_turn (u i : Fin m) (j : Fin r) :
    turn (slot h (u,0)) (slot h (i,j)) = slot h (turn u i,Fin.rev j) := by
  rw [turn,slot_diff,slot_back,slot_add]
  rfl

theorem slot_front (hm : Even m) (u i : Fin m) (j : Fin r) :
    front (slot h (u,0)) (slot h (i,j)) ↔ front u i := by
  rw [front,front,slot_diff,slot_val]
  obtain ⟨k,hk⟩ := hm
  have he : N = 2*(r*k) := by rw [h,hk]; ring
  have hr := NeZero.pos r
  have hj := j.isLt
  constructor
  · intro ha
    have hi : (i-u).val < k := by
      by_contra! hn
      have := Nat.mul_le_mul_left r hn
      omega
    omega
  intro ha
  have hi := Nat.mul_le_mul_left r (show (i-u).val+1 ≤ k by omega)
  rw [Nat.mul_add,mul_one] at hi
  omega

end XY.Square.Facet
