module

public import XXZ.BathBond

/-!
# Position of each extra spin at the opposite end of its own half-bond
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bath

open Finset Matrix Mirror

variable {X I : Type} [Fintype X] [Fintype I] {L : ℕ}
  {ψ : Wave X} {u v w a c r s t K α β : ℝ} {i j : X} {B : Frame}

abbrev Arm := Option (Bool × Bool)
abbrev Node (L : ℕ) := Site L × Arm

def site (x : Site L) : Node L := (x,none)
def fwd (b : Bool) (x : Site L) : Node L := (x,some (b,false))
def rev (b : Bool) (x : Site L) : Node L := (x,some (b,true))
def place (p : Node L) :=
  match p.2 with
  | none => p.1
  | some (b,false) => p.1 + project L (step b)
  | some (b,true) => p.1 - project L (step b)

def switch (a : Bool) (y : Site L) (p : Node L) : Node L :=
  (Mirror.flip a y p.1,p.2.map fun d => (d.1,if a=d.1 then !d.2 else d.2))

theorem switch_sq (a : Bool) (y : Site L) : Function.Involutive (switch a y) := by
  rintro ⟨x,_|⟨b,c⟩⟩
  · simp [switch,flip_sq _ _ _]
  by_cases h : a=b <;> simp [switch,h,flip_sq _ _ _]

theorem place_switch (a : Bool) (y : Site L) (p : Node L) :
    place (switch a y p) = Mirror.flip a y (place p) := by
  have hm (b : Bool) (x : Site L) :
      Mirror.flip a y (x - project L (step b)) =
       if a=b then Mirror.flip a y x + project L (step b) else Mirror.flip a y x - project L (step b) := by
    have hx := flip_step a b y (x-project L (step b))
    rw [sub_add_cancel] at hx
    split_ifs at hx ⊢ <;> rw [hx] <;> abel
  rcases p with ⟨x,_|⟨b,c⟩⟩
  · rfl
  cases c <;> by_cases h : a=b <;> simp [switch,place,h,hm,flip_step]
  simpa [h] using (hm b x).symm

def part (a : Bool) (y : Site L) (p : Node L) := near a y (place p)

theorem part_flip (h : Even (L+3)) (a : Bool) (y : Site L) (p : Node L) :
    part a y (switch a y p) ↔ ¬ part a y p := by rw [part,place_switch,near_flip h]; rfl

def splitGrid (h : Even (L+3)) (a : Bool) (y : Site L) :
    Partition (Node L) {p : Node L // part a y p} where
  l := Function.Embedding.subtype _
  r := ⟨fun i => switch a y i.val,fun _ _ he => Subtype.ext ((switch_sq _ _).injective he)⟩
  dis := by
    intro i j he
    change i.val = switch a y j.val at he
    exact ((part_flip h a y j.val).mp (he ▸ i.property)) j.property
  all := by
    intro x
    by_cases hx : part a y x
    · exact ⟨⟨x,hx⟩,Or.inl rfl⟩
    · exact ⟨⟨switch a y x,(part_flip h a y x).mpr hx⟩,Or.inr (switch_sq _ _ x).symm⟩

end XY.Square.Bath
