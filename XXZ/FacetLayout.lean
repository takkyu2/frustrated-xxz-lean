module

public import XXZ.FacetShade

/-!
# Rectangular partitions of the time circle and both spatial axes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Facet

open Finset Matrix NormedSpace Mirror Crown
open scoped Matrix.Norms.Operator

variable {t K h β a c C ρ : ℝ} {L R : ℕ}

variable {N : ℕ} [NeZero N]

structure Partition (n : ℕ) where
  count : ℕ
  width : ℕ
  even : Even count
  size : n = count*width

namespace Partition

variable (p : Partition N)

instance count_ne : NeZero p.count := ⟨fun he => NeZero.ne N (by rw [p.size,he,zero_mul])⟩
instance width_ne : NeZero p.width := ⟨fun he => NeZero.ne N (by rw [p.size,he,mul_zero])⟩

omit [NeZero N] in
theorem even_N (p : Partition N) : Even N := p.size.symm ▸ p.even.mul_right p.width

def atCut (u : Fin p.count) := slot p.size (u,0)

def mirror (u : Fin p.count) := fold p.even u
def full (u : Fin p.count) := fold p.even_N (p.atCut u)

theorem inside (u i : Fin p.count) (j : Fin p.width) :
    (p.full u).left (slot p.size (i,j)) ↔ (p.mirror u).left i :=
  slot_front p.size p.even u i j

theorem outside (u i : Fin p.count) (j : Fin p.width) :
    (p.full u).rev (slot p.size (i,j)) = slot p.size ((p.mirror u).rev i,Fin.rev j) :=
  slot_turn p.size u i j

end Partition

structure Layout (L N : ℕ) where
  t : Partition N
  x : Partition (L+3)
  y : Partition (L+3)

namespace Layout

variable (p : Layout L N)

abbrev Blocks (p : Layout L N) := Grid p.t.count p.x.count p.y.count
abbrev Inner (p : Layout L N) := Grid p.t.width p.x.width p.y.width

omit [NeZero N] in
theorem even (p : Layout L N) : Even (L+3) := p.x.even_N
omit [NeZero N] in
theorem parity (p : Layout L N) : 2 ∣ L+3 := even_iff_two_dvd.mp p.even

def pos (i : p.Blocks) (j : p.Inner) : Mark L N :=
  (slot p.t.size (i.1,j.1),slot p.x.size (i.2.1,j.2.1),slot p.y.size (i.2.2,j.2.2))

def view (i : p.Blocks) (v : Film L N) (j : p.Inner) :=
  dye p.parity (v (p.pos i j).1) (p.pos i j).2

def hit (T : (p.Inner → Bool) → Prop) (i : p.Blocks) (v : Film L N) :=
  T (p.view i v)

def horiz (u : Fin p.x.count) : Face p.Blocks := band byX (p.x.mirror u)
def vert (u : Fin p.y.count) : Face p.Blocks := band byY (p.y.mirror u)
def temporal (u : Fin p.t.count) : Face p.Blocks := band byT (p.t.mirror u)

def warpx (j : p.Inner) : p.Inner := (j.1,Fin.rev j.2.1,j.2.2)
def warpy (j : p.Inner) : p.Inner := (j.1,j.2.1,Fin.rev j.2.2)
def warpt (j : p.Inner) : p.Inner := (Fin.rev j.1,j.2)

end Layout

end XY.Square.Facet
