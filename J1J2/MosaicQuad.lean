module

public import J1J2.MosaicDyad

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


inductive Hue
  | xx
  | yy
  | zz
deriving DecidableEq

def Hue.letter (x : Fin n) : Hue → Mask
  | .xx => bitX x
  | .yy => bitY x
  | .zz => bitZ x

theorem Hue.small (a : Hue) (x : Fin n) : (a.letter x).x < 2^n := by
  cases a
  · exact single_lt x
  · exact single_lt x
  · change 0 < 2^n
    positivity

theorem Hue.rescale (a : Hue) (u : Fin n ↪ Fin k) (x : Fin n) :
    extendOp u ((a.letter x).op n) = (a.letter (u x)).op k := by
  cases a <;>
    simp only [letter,x_op,y_op,z_op,spinX,Instrument.skewY,spinZ,XY.hop,extend_smul,
      extend_add,extend_sub,extend_mul,relabel_ladder,extend_one]

theorem Mask.clean {a b : Mask} (h : a.z &&& b.x = 0) (hs : b.x < 2^n) :
    a.op n * b.op n = (a.join b).op n := by
  rw [Mask.product a b hs]
  simp [factor,h,parity_zero]

abbrev Palette := Fin 4 → Hue
abbrev Quad := Fin 4 → Node

def tensor (p : Palette) : Op (Fin 4) :=
  ((p 0).letter (0 : Fin 4)).op 4 * ((p 1).letter (1 : Fin 4)).op 4 *
  ((p 2).letter (2 : Fin 4)).op 4 * ((p 3).letter (3 : Fin 4)).op 4

namespace Quad

def tags (v : Quad) (p : Palette) (i : Fin 4) := (p i).letter (v i)
def first (v : Quad) (p : Palette) := (v.tags p 0).join (v.tags p 1)
def triple (v : Quad) (p : Palette) := (v.first p).join (v.tags p 2)
def full (v : Quad) (p : Palette) := (v.triple p).join (v.tags p 3)

def good (v : Quad) (p : Palette) :=
  (∀ i j, v i = v j → i = j) ∧
  (v.tags p 0).z &&& (v.tags p 1).x = 0 ∧
  (v.first p).z &&& (v.tags p 2).x = 0 ∧
  (v.triple p).z &&& (v.tags p 3).x = 0

instance (v : Quad) (p : Palette) : Decidable (v.good p) := by unfold good; infer_instance

variable {v : Quad} {p : Palette}

def embed (h : v.good p) : Fin 4 ↪ Node := ⟨v, fun i j => h.1 i j⟩

theorem expand (h : v.good p) :
    extendOp (embed h) (tensor p) = (v.full p).op 13 := by
  simp only [tensor,extend_mul,Hue.rescale]
  change (v.tags p 0).op 13 * (v.tags p 1).op 13 * (v.tags p 2).op 13 *
    (v.tags p 3).op 13 = _
  erw [Mask.clean h.2.1 (Hue.small ..),Mask.clean h.2.2.1 (Hue.small ..),
    Mask.clean h.2.2.2 (Hue.small ..)]
  rfl

theorem local_value (h : v.good p) (hw : TI ω) (θ : Fin 8) :
    moment (pull (place θ) ω) ((v.full p).op 13) =
    moment (pull ((embed h).trans (place θ)) ω) (tensor p) := by
  rw [← expand h,(hw.1.valid.rep _).embedded,← pull_comp]
  rfl

end Quad

end Mosaic
end FrustratedXXZ
