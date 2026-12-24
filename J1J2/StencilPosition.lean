module

public import J1J2.StencilDigits

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Stencil

open TorusFee TorusFee.Harmonic

variable {r n m w : ℕ} {B t : ℤ}

def span (w : ℕ) := 2*w+1

abbrev Count (w : ℕ) := (w+1)*(w+1)
abbrev Slots (w : ℕ) := span w * span w

def pos (w i : ℕ) := span w * (i / (w+1)) + i % (w+1)
def prev (w i : ℕ) := span w * (w - i / (w+1)) + (w - i % (w+1))

def loc (w : ℕ) (i : Fin (Count w)) : Cell := ((i.val / (w+1):ℕ),(i.val % (w+1):ℕ))

def ray (w i : ℕ) : Cell :=
  (((i / span w:ℕ):ℤ) - w, ((i % span w:ℕ):ℤ) - w)

theorem small (i : Fin (Count w)) :
    i.val / (w+1) ≤ w ∧ i.val % (w+1) ≤ w :=
  ⟨Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr i.isLt),
    Nat.le_of_lt_succ (Nat.mod_lt _ (by omega))⟩

theorem prev_pos (i j : Fin (Count w)) :
    prev w i.val + pos w j.val =
      span w * (w - i.val/(w+1) + j.val/(w+1)) + (w - i.val%(w+1) + j.val%(w+1)) := by
  rw [prev,pos,mul_add]
  omega

theorem bounds (i j : Fin (Count w)) :
    w - i.val/(w+1) + j.val/(w+1) < span w ∧
    w - i.val%(w+1) + j.val%(w+1) < span w := by
  rw [span,two_mul]
  exact ⟨Nat.lt_succ_of_le (Nat.add_le_add (Nat.sub_le _ _) (small j).1),
    Nat.lt_succ_of_le (Nat.add_le_add (Nat.sub_le _ _) (small j).2)⟩

def which (i j : Fin (Count w)) : Fin (Slots w) :=
  ⟨prev w i.val + pos w j.val,by
    rw [prev_pos]
    obtain ⟨hx,hy⟩ := bounds i j
    refine lt_of_lt_of_le (Nat.add_lt_add_left hy _) ?_
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left _ hx⟩

theorem ray_at (i j : Fin (Count w)) :
    ray w (which i j).val = loc w j - loc w i := by
  have hs : 0 < span w := by unfold span; omega
  have hy := (bounds i j).2
  have hi := small i
  simp only [which,ray,prev_pos,loc,Prod.mk_sub_mk,Prod.mk.injEq]
  rw [Nat.mul_add_div hs,Nat.mul_add_mod,Nat.div_eq_of_lt hy,Nat.mod_eq_of_lt hy]
  omega

end Stencil
end FrustratedXXZ
