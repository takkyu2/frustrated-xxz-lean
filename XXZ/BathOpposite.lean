module

public import XXZ.BathGrid

/-!
# Reindexing the horizontal and vertical bonds
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bath

open Finset Matrix Mirror

variable {X I : Type} [Fintype X] [Fintype I] {L : ℕ}
  {ψ : Wave X} {u v w a c r s t K α β : ℝ} {i j : X} {B : Frame}

variable {h : Even (L+3)} {a b : Bool} {x y : Site L} {φ : Wave (Node L)}

def evaluate (B : Frame) (f : Bool) (φ : Wave (Node L)) (b : Bool) (x : Site L) :=
  let z := x + project L (step b)
  rate f B φ (site x) (rev b z) (site z) (fwd b x)

def opposite (a b : Bool) (y x : Site L) :=
  if a=b then Mirror.flip a y x - project L (step b) else Mirror.flip a y x

theorem opposite_val (a b : Bool) (y x : Site L) (B : Frame) (f : Bool) (φ : Wave (Node L)) :
    let z := x + project L (step b)
    evaluate B f φ b (opposite a b y x) =
      rate f B φ (switch a y (site x)) (switch a y (rev b z))
        (switch a y (site z)) (switch a y (fwd b x)) := by
  dsimp only [evaluate]
  by_cases he : a=b
  · rw [rate_symm]
    simp [switch,opposite,site,fwd,rev,flip_step,he]
  simp [switch,opposite,site,fwd,rev,flip_step,he]

theorem opposite_sum (a b : Bool) (y : Site L) (F : Site L → ℝ) :
    ∑ x : Site L, F (opposite a b y x) = ∑ x, F x := by
  let e := (flip_sq a y).toPerm
  by_cases he : a=b
  · subst b
    simp only [opposite,ite_true]
    exact Equiv.sum_comp (e.trans (Equiv.subRight (project L (step a)))) F
  simp only [opposite,ite_eq_right he]
  exact Equiv.sum_comp e F

theorem crossed (h : Even (L+3)) (hc : ¬(near a y x ↔ near a y (x + project L (step b)))) :
    switch a y (site x) = site (x + project L (step b)) ∧
    switch a y (rev b (x + project L (step b))) = fwd b x ∧ opposite a b y x = x := by
  have hf := flip_cross h a b y x hc
  have he : a=b := by
    by_contra hn
    apply hc
    cases a <;> cases b <;> simp_all [near,shiftAxis,project,step]
  have hr : Mirror.flip a y (x + project L (step b)) = x := by rw [← hf]; exact flip_sq _ _ _
  subst b
  simp [switch,site,rev,fwd,opposite,hr,hf]

end XY.Square.Bath
