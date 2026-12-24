module

public import J1J2.FoldMirror

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Fold

open Sector Diag

variable {α β : Type} {P : α → Prop} {Q : β → Prop} {ε : ℝ}

def sign (b : Bool) : ℤ := if b then -1 else 1

theorem sign_sq (b : Bool) : sign b * sign b = 1 := by cases b <;> decide

/-- Symmetry frame consisting of two lattice reflections and an optional spin reversal
(which acts as the identity in noncentral charge sectors). -/
structure Frame (α : Type) where
  x : α → α
  y : α → α
  z : α → α
  xx : Function.Involutive x
  yy : Function.Involutive y
  zz : Function.Involutive z
  xy : Function.Commute x y
  xz : Function.Commute x z
  yz : Function.Commute y z

structure Respects (F : Frame α) (A : α → α → ℤ) : Prop where
  symm : ∀ i j, A i j = A j i
  x : Invariant A F.x
  y : Invariant A F.y
  z : Invariant A F.z

variable {F : Frame α} {A : α → α → ℤ}

theorem part_symm {p : α → α} (h : ∀ i j, A i j = A j i)
    (hi : Invariant A p) (s : ℤ) (i j : α) :
    part A p s i j = part A p s j i := by
  unfold part
  rw [h i j,h i (p j),hi j i]

structure Bits where
  x : Bool
  y : Bool
  z : Bool
  deriving DecidableEq

def frameAct (F : Frame α) (b : Bits) (i : α) :=
  (if b.x then F.x else id) ((if b.y then F.y else id) ((if b.z then F.z else id) i))

def phase (s b : Bits) : ℤ :=
  (if b.x then sign s.x else 1) * ((if b.y then sign s.y else 1) *
    (if b.z then sign s.z else 1))

theorem phase_bound (s b : Bits) : |phase s b| ≤ 1 := by
  rcases s with ⟨_|_,_|_,_|_⟩ <;> rcases b with ⟨_|_,_|_,_|_⟩ <;> decide

def project (F : Frame α) (A : α → α → ℤ) (s : Bits) :=
  part (part (part A F.x (sign s.x)) F.y (sign s.y)) F.z (sign s.z)

theorem Respects.sym_project (h : Respects F A) (s : Bits) (i j : α) :
    project F A s i j = project F A s j i :=
  part_symm (part_symm (part_symm h.symm h.x _) (h.y.part F.xy.symm _) _)
    ((h.z.part F.xz.symm _).part F.yz.symm _) _ i j

theorem Character.maybe {p : α → α} {a : ℤ} (h : Character A p a) (b : Bool) (i : α) :
    Related A ((if b then p else id) i) i (if b then a else 1) := by
  cases b
  · exact Related.refl A i
  exact h.related i

theorem Respects.relation (h : Respects F A) (s b : Bits) (i : α) :
    Related (project F A s) (frameAct F b i) i (phase s b) := by
  have hx : Character (project F A s) F.x (sign s.x) :=
    ((h.x.character F.xx (sign_sq _)).part F.xy _).part F.xz _
  have hy : Character (project F A s) F.y (sign s.y) :=
    ((h.y.part F.xy.symm _).character F.yy (sign_sq _)).part F.yz _
  have hz : Character (project F A s) F.z (sign s.z) :=
    ((h.z.part F.xz.symm _).part F.yz.symm _).character F.zz (sign_sq _)
  exact (hx.maybe b.x _).chain ((hy.maybe b.y _).chain (hz.maybe b.z i))

theorem Close.project_all (F : Frame α)
    (h : ∀ b, Close P (project F A b) ε) : Close P A ε := by
  apply Close.split F.x <;> apply Close.split F.y <;> apply Close.split F.z
  · exact h ⟨false,false,false⟩
  · exact h ⟨false,false,true⟩
  · exact h ⟨false,true,false⟩
  · exact h ⟨false,true,true⟩
  · exact h ⟨true,false,false⟩
  · exact h ⟨true,false,true⟩
  · exact h ⟨true,true,false⟩
  · exact h ⟨true,true,true⟩

end Fold
end FrustratedXXZ
