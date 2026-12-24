module

public import J1J2.MosaicRot

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Mosaic

open Sector Diag Fold

variable {n k d i j : ℕ} {σ τ : Spin n} {m : Table (Fin n)}

variable {X Y ι : Type} [Fintype X] [Fintype Y] [Fintype ι]
  {ω : State} {K t g : ℝ}


open Diamond Stencil TorusFee TorusFee.Harmonic Auxiliary

variable {w r : ℕ}


/-- The numbering of translation classes is arbitrary. Only the first
17 slots have an agreed interpretation. -/
abbrev Idx := Fin 4096

inductive View
  | unit
  | axisX (a : Shell)
  | axisZ (a : Shell)
  | four (p : Palette) (v : Quad)

def View.read (ω : State) : View → ℝ
  | .unit => 1
  | .axisX i => 4 * average (transverseKernel ω) i
  | .axisZ i => 4 * average (zPair ω) i
  | .four p v => signal ω (v.full p)

inductive Origin
  | unit
  | axisX (a : Rod)
  | axisY (a : Rod)
  | axisZ (a : Rod)
  | shifted (v : Quad) (θ : Fin 8)

def Origin.accept (a : Mask) (b : View) (negative : Bool) (o : Origin) : Bool :=
  match b, negative, o with
  | .unit, false, .unit => decide (a = scalarTag)
  | .axisX i, false, .axisX x => decide (a = x.xx ∧ i = x.bin)
  | .axisX i, true, .axisY x => decide (a = x.yy ∧ i = x.bin)
  | .axisZ i, false, .axisZ x => decide (a = x.zz ∧ i = x.bin)
  | .four p z, false, .shifted v θ =>
      decide (a = v.full p ∧ v.good p ∧ z.good p ∧ Quad.aligned v z θ)
  | _,_,_ => false

theorem Origin.spec {a : Mask} {b : View} {negative : Bool} {o : Origin}
    (h : o.accept a b negative) (hw : TI ω) (hb : Balanced ω) :
    signal ω a = (Fold.sign negative:ℝ) * b.read ω := by
  cases b <;> cases negative <;> cases o <;>
    simp [accept,View.read,Fold.sign] at h ⊢
  · subst a
    exact scalar_signal hw
  · rw [h.1,h.2,x_signal hw]
  · rw [h.1,h.2,y_signal hw hb,x_signal hw]
  · rw [h.1,h.2,z_signal hw]
  · rw [h.1]
    exact Quad.same h.2.1 h.2.2.1 h.2.2.2 hw

structure Label where
  tag : Mask
  index : Idx
  negative : Bool
  witness : Origin

def Label.check (f : Idx → View) (x : Label) :=
  x.witness.accept x.tag (f x.index) x.negative

inductive Book
  | page (x : Label)
  | split (k : ℕ) (l r : Book)

namespace Book

def audit (f : Idx → View) : Book → Bool
  | .page x => x.check f
  | .split _ l r => l.audit f && r.audit f

def lookup (k : ℕ) : Book → Label
  | .page x => x
  | .split t l r => bif Nat.blt k t then l.lookup k else r.lookup k

def find (a : Mask) (b : Book) := b.lookup (a.x*8192+a.z)

theorem checked {b : Book} {f : Idx → View} (h : b.audit f) (k : ℕ) :
    (b.lookup k).check f := by
  induction b with
  | page x => exact h
  | split t l r il ir =>
    simp only [audit,Bool.and_eq_true] at h
    simp only [lookup,Bool.cond_eq_ite]
    split
    · exact il h.1
    · exact ir h.2

theorem combine {l r : Book} {f : Idx → View} {k : ℕ}
    (hl : l.audit f) (hr : r.audit f) : (Book.split k l r).audit f := by
  simp only [audit,hl,hr,Bool.and_self]

end Book

end Mosaic
end FrustratedXXZ
