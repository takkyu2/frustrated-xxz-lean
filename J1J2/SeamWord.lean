module

public import J1J2.SeamPressure
public import J1J2.DoubleGrade

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

namespace Seam

open XY Matrix Finset SquareBand
open scoped MatrixOrder

open XY.Square XY.Square.Neel

open Trial.Double


inductive Letter where
  | x | y | z
  deriving DecidableEq

abbrev Signal (X : Type) := List (X × Letter)
open Letter

variable {X Y : Type} [Fintype X] [Fintype Y]

def pulse (i : X) : Letter → Op X
  | .x => pauliX i
  | .y => skewY i
  | .z => pauliZ i

def transmit : Signal X → Op X
  | [] => 1
  | (i,b)::w => pulse i b * transmit w

def rename (f : X → Y) (w : Signal X) : Signal Y :=
  w.map fun a => (f a.1,a.2)

theorem lift_signal (f : X ↪ Y) (w : Signal X) :
    extendOp f (transmit w) = transmit (rename f w) := by
  induction w with
  | nil => simp [transmit,rename]
  | cons a w ih =>
    obtain ⟨i,b⟩ := a
    cases b <;> simp [transmit,rename,extend_mul,pulse,lift_x,lift_y,lift_z,ih]

theorem transmit_append (v w : Signal X) :
    transmit (v++w) = transmit v * transmit w := by
  induction v with
  | nil => simp [transmit]
  | cons a v ih =>
    obtain ⟨i,b⟩ := a
    rw [List.cons_append,transmit,transmit,ih,Matrix.mul_assoc]

def clashes [DecidableEq X] (j : X) (b : Letter) : Signal X → Bool
  | [] => false
  | (i,c)::w => (decide (i=j) && decide (c≠b)) ^^ clashes j b w

variable [DecidableEq X]

theorem single_x (i j : X) (c : Letter) :
    Grade (pulse i c) (pauliX j) (decide (i=j) && decide (c≠x)) := by
  by_cases h : i = j
  · subst i
    cases c <;> simp [pulse,Grade]
    · exact anti_yx _
    exact anti_zx _
  cases c <;> simp [pulse,Grade,h]
  · exact x_x _ _
  · exact (x_y (Ne.symm h)).symm
  exact z_x h

theorem single_y (i j : X) (c : Letter) :
    Grade (pulse i c) (skewY j) (decide (i=j) && decide (c≠y)) := by
  by_cases h : i = j
  · subst i
    cases c <;> simp [pulse,Grade]
    · exact (anti_yx _).symm
    exact anti_zy _
  cases c <;> simp [pulse,Grade,h]
  · exact x_y h
  · exact y_y _ _
  exact z_y h

theorem signal_x (j : X) (w : Signal X) :
    Grade (transmit w) (pauliX j) (clashes j x w) := by
  induction w with
  | nil => exact Commute.one_left _
  | cons a w ih => exact (single_x _ _ _).prod ih

theorem signal_y (j : X) (w : Signal X) :
    Grade (transmit w) (skewY j) (clashes j y w) := by
  induction w with
  | nil => exact Commute.one_left _
  | cons a w ih => exact (single_y _ _ _).prod ih

end Seam

end FrustratedXXZ
