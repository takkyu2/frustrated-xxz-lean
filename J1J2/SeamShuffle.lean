module

public import J1J2.SeamWord
public import J1J2.DoubleWire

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


open Letter

structure Arrow (X : Type) where
  src : X
  dst : X
  ne : src ≠ dst

variable {X Y : Type} [Fintype X] [Fintype Y]

def Arrow.graph (e : Arrow X) : Bipart Unit X where
  src _ := e.src
  dst _ := e.dst
  apart _ _ := e.ne
  unique _ _ := Subsingleton.elim _ _

def Arrow.map (e : Arrow X) (f : X ↪ Y) : Arrow Y :=
  ⟨f e.src, f e.dst, f.injective.ne e.ne⟩

def Arrow.gate (e : Arrow X) (r : Rotor) := e.graph.circuit.gate r ()

theorem Arrow.unit (e : Arrow X) (r : Rotor) : IsGate (e.gate r) :=
  e.graph.circuit.gate_unit _ _

theorem Arrow.lift (e : Arrow X) (f : X ↪ Y) (r : Rotor) :
    extendOp f (e.gate r) = (e.map f).gate r := by
  change extendOp f ((r.a:ℂ) • 1 + (r.b:ℂ) • (skewY e.src * pauliX e.dst)) = _
  rw [extend_add,extend_smul,extend_smul,extend_one,extend_mul,lift_y,lift_x]
  rfl

def pulseTrain (r : Rotor) : List (Arrow X) → Op X
  | [] => 1
  | e::l => e.gate r * pulseTrain r l

def Arrow.concat (e : Arrow X) (w : Signal X) := w ++ [(e.src,y),(e.dst,x)]

def Arrow.hits [DecidableEq X] (e : Arrow X) (w : Signal X) :=
  clashes e.src y w ^^ clashes e.dst x w

theorem Arrow.cross (e : Arrow X) [DecidableEq X] (r : Rotor) (w : Signal X) :
    act (e.gate r) (transmit w) = if e.hits w then
      (r.cos:ℂ) • transmit w + (r.sin:ℂ) • transmit (e.concat w) else transmit w := by
  have hg : Grade (transmit w) (e.graph.circuit.P ()) (e.hits w) :=
    (signal_y _ w).both (signal_x _ w)
  split <;> rename_i he
  · rw [he] at hg
    have ha : Anti (transmit w) (e.graph.circuit.P ()) := hg
    rw [gate,e.graph.circuit.gate_anti _ _ ha.symm, show e.graph.circuit.P () * transmit w = _
      from ha.symm,smul_neg,sub_neg_eq_add,concat,transmit_append,transmit,transmit,
      transmit,Matrix.mul_one]
    rfl
  have hc : Commute (transmit w) (e.graph.circuit.P ()) := by simpa [Grade,he] using hg
  exact (e.unit r).fixed (e.graph.circuit.gate_commute _ _ hc)

def emit [DecidableEq X] (p : Ratio) (F : Signal X → ℤ) :
    List (Arrow X) → Signal X → ℤ
  | [], w => F w
  | e::l, w => if e.hits w then
      p.c * emit p F l w + p.s * emit p F l (e.concat w)
    else (p.d:ℤ) * emit p F l w

theorem emit_eq [DecidableEq X] {p : Ratio} {r : Rotor} (hp : p.Valid r)
    {m : Table X} {D : ℂ} {F : Signal X → ℤ} (h : ∀ w, D * moment m (transmit w) = F w)
    (l : List (Arrow X)) (w : Signal X) :
    (p.d:ℂ)^l.length * D * moment m (act (pulseTrain r l) (transmit w)) = emit p F l w := by
  induction l generalizing w with
  | nil => simpa [pulseTrain,act,emit] using h w
  | cons e l ih =>
    rw [pulseTrain,act_comp,e.cross,emit,List.length_cons,pow_succ']
    split
    · rw [act_add,act_smul,act_smul,moment_add,moment_smul,moment_smul,Int.cast_add,
        Int.cast_mul,Int.cast_mul,← ih w,← ih (e.concat w)]
      have hc : (p.d:ℂ)*r.cos = (p.c:ℂ) := by exact_mod_cast hp.cos
      have hs : (p.d:ℂ)*r.sin = (p.s:ℂ) := by exact_mod_cast hp.sin
      rw [← hc,← hs]
      ring
    rw [Int.cast_mul,Int.cast_natCast,← ih w]
    ring

end Seam

end FrustratedXXZ
