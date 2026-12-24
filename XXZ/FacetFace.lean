module

public import XXZ.FacetRibbon

/-!
# Splitting a finite array along a fixed-point-free reflection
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

structure Face (Y : Type) where
  left : Y → Prop
  rev : Y → Y
  inv : Function.Involutive rev
  swap : ∀ i, left (rev i) ↔ ¬left i

namespace Face

variable {Y Z : Type} (q : Face Y)
abbrev Half (q : Face Y) := {i // q.left i}

def pick (i : Y) : q.Half :=
  if h : q.left i then ⟨i,h⟩ else ⟨q.rev i,(q.swap i).mpr h⟩

theorem pick_left {i : Y} (h : q.left i) : (q.pick i).val = i := by simp [pick,h]

theorem pick_right {i : Y} (h : ¬q.left i) : (q.pick i).val = q.rev i := by simp [pick,h]

theorem pick_rev (i : Y) : q.pick (q.rev i) = q.pick i := by
  apply Subtype.ext
  by_cases h : q.left i
  · rw [q.pick_left h,q.pick_right ((q.swap i).not.mpr (not_not.mpr h)),q.inv]
  rw [q.pick_left ((q.swap i).mpr h),q.pick_right h]

def stitch (q : Face Y) (Z : Type) : ((q.Half → Z) × (q.Half → Z)) ≃ (Y → Z) where
  toFun p i := if q.left i then p.1 (q.pick i) else p.2 (q.pick i)
  invFun v := (fun i => v i.val,fun i => v (q.rev i.val))
  left_inv p := by
    apply Prod.ext
    · funext i
      have hi : q.pick i.val = i := Subtype.ext (q.pick_left i.property)
      simp [hi,i.property]
    funext i
    have hi : q.pick i.val = i := Subtype.ext (q.pick_left i.property)
    simp [q.swap,hi,i.property,pick_rev]
  right_inv w := by
    funext i
    by_cases h : q.left i
    · simp [h,q.pick_left h]
    simp [h,q.pick_right h,q.inv i]

theorem get_left {i : Y} (h : q.left i) (x y : q.Half → Z) :
    q.stitch Z (x,y) i = x (q.pick i) := by simp [stitch,h]

theorem get_right {i : Y} (h : ¬ q.left i) (x y : q.Half → Z) :
    q.stitch Z (x,y) i = y (q.pick i) := by simp [stitch,h]

theorem cross_left {i : Y} (h : q.left i) (x y : q.Half → Z) :
    q.stitch Z (x,y) (q.rev i) = y (q.pick i) := by
  rw [get_right q ((q.swap i).not.mpr (not_not.mpr h)),pick_rev]

theorem cross_right {i : Y} (h : ¬q.left i) (x y : q.Half → Z) :
    q.stitch Z (x,y) (q.rev i) = x (q.pick i) := by
  rw [get_left q ((q.swap i).mpr h),pick_rev]

end Face

end XY.Square.Facet
