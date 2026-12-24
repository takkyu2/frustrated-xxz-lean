module

public import XXZ.Split

/-!
# Bond-centered reflection on either axis of the even square torus
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Mirror


variable {L : ℕ}

def side (x : Coord L) := 2*x.val < L+3
def ref (x : Coord L) : Coord L := -1-x

theorem ref_sq (x : Coord L) : ref (ref x) = x := by simp [ref]

theorem val_ref (x : Coord L) : (ref x).val = L+2 - x.val := by
  have hl := ZMod.val_lt x
  rw [ref,ZMod.val_sub (by rw [ZMod.val_neg_one]; omega),ZMod.val_neg_one]

theorem side_ref (h : Even (L+3)) (x : Coord L) : side (ref x) ↔ ¬side x := by
  obtain ⟨u,hu⟩ := h
  unfold side
  rw [val_ref]
  omega

theorem side_cross (h : Even (L+3)) (x : Coord L)
    (ha : ¬ (side x ↔ side (x+1))) : ref x = x+1 := by
  obtain ⟨u,hu⟩ := h
  apply ZMod.val_injective
  unfold side at ha
  have hx := ZMod.val_lt x
  have : Fact (1 < L+3) := ⟨by omega⟩
  have hv : (1 : Coord L).val = 1 := ZMod.val_one _
  rw [val_ref,ZMod.val_add,hv]
  rw [ZMod.val_add,hv] at ha
  by_cases hm : x.val+1 < L+3
  · rw [Nat.mod_eq_of_lt hm] at ha ⊢
    omega
  · rw [show x.val+1 = L+3 by omega,Nat.mod_self] at ha ⊢
    omega

def shiftAxis (a : Bool) (x : Site L) := if a then x.2 else x.1
def flip (a : Bool) (u x : Site L) : Site L :=
  if a then (x.1,u.2+ref (x.2-u.2)) else (u.1+ref (x.1-u.1),x.2)

theorem flip_sq (a : Bool) (u : Site L) : Function.Involutive (flip a u) := by
  intro x
  cases a <;> simp [flip,ref]

theorem flip_step (a b : Bool) (u x : Site L) :
    flip a u (x + project L (step b)) =
      if a = b then flip a u x - project L (step b) else flip a u x + project L (step b) := by
  cases a <;> cases b <;> simp [flip,ref,project,step] <;> abel

theorem axis_flip (a : Bool) (u x : Site L) :
    shiftAxis a (flip a u x - u) = ref (shiftAxis a (x-u)) := by
  cases a <;> simp [shiftAxis,flip]

def near (a : Bool) (u x : Site L) := side (shiftAxis a (x-u))

theorem near_flip (h : Even (L+3)) (a : Bool) (u x : Site L) :
    near a u (flip a u x) ↔ ¬near a u x := by rw [near,axis_flip,side_ref h,near]

theorem flip_cross (h : Even (L+3)) (a b : Bool) (u x : Site L)
    (hc : ¬ (near a u x ↔ near a u (x + project L (step b)))) :
    flip a u x = x + project L (step b) := by
  by_cases he : a = b
  · subst b
    have hx := side_cross h (shiftAxis a (x-u)) (by
      unfold near at hc
      have hu : shiftAxis a (x + project L (step a) - u) = shiftAxis a (x-u) + 1 := by
        cases a <;> simp [shiftAxis,step,project] <;> abel
      rwa [hu] at hc)
    cases a <;> simp [shiftAxis,flip,step,project] at hx ⊢ <;> rw [hx] <;> ext <;> simp <;> abel
  · exfalso
    apply hc
    cases a <;> cases b <;> simp_all [near,shiftAxis,project,step]

theorem start_cross (a : Bool) (x : Site L) :
    flip a (x + project L (step a)) x = x + project L (step a) := by
  cases a <;> ext <;> simp [flip,ref,step,project]

def line (h : Even (L+3)) (a : Bool) (u : Site L) :
    Cut (Site L) {x : Site L // near a u x} where
  l := Function.Embedding.subtype _
  r := ⟨fun i => flip a u i.val,fun _ _ he => Subtype.ext ((flip_sq _ _).injective he)⟩
  dis := by
    intro i j he
    change i.val = flip a u j.val at he
    exact ((near_flip h a u j.val).mp (he ▸ i.property)) j.property
  all := by
    intro x
    by_cases hx : near a u x
    · exact ⟨⟨x,hx⟩,Or.inl rfl⟩
    · exact ⟨⟨flip a u x,(near_flip h a u x).mpr hx⟩,Or.inr (flip_sq _ _ x).symm⟩

end XY.Square.Mirror
