module

public import J1J2.MosaicPackets
public import J1J2.BlendPrice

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


namespace Tape

open Blend

def atX (i : Shell) : Idx := ⟨i.val+1, by omega⟩
def atZ (i : Shell) : Idx := ⟨i.val+9, by omega⟩

structure Basis (f : Idx → View) : Prop where
  unit : f 0 = .unit
  x : ∀ i, f (atX i) = .axisX i
  z : ∀ i, f (atZ i) = .axisZ i

variable {f : Idx → View}

theorem model0 (h : Basis f) (a : ℤ) :
    Models (values ω f) (single 0 a) a := by
  refine (exact_single _ _).congr ?_
  simp [values,h.unit,View.read]

theorem modelX (h : Basis f) (i : Shell) (a : ℤ) :
    Models (values ω f) (single (atX i) a)
      ((a:ℝ)*(4 * average (transverseKernel ω) i)) := by
  refine (exact_single _ _).congr ?_
  simp only [values,h.x,View.read]

theorem modelZ (h : Basis f) (i : Shell) (a : ℤ) :
    Models (values ω f) (single (atZ i) a)
      ((a:ℝ)*(4 * average (zPair ω) i)) := by
  refine (exact_single _ _).congr ?_
  simp only [values,h.z,View.read]

def charges (s : Stamp) : Tape :=
  (single (atX 0) s.t.x).add
      ((single (atZ 0) s.t.z).add
      ((single (atX 1) s.t.y).add
      ((single (atZ 1) s.t.v).add
      ((single (atX 2) (-s.q.third)).add
      ((single (atX 3) (-s.q.fourth)).add
      ((single (atX 4) (-s.q.fifth)).add
      ((single (atX 5) (-s.q.sixth)).add
      ((single (atX 6) (-s.q.seventh)).add
      (single (atX 7) (-s.q.eighth))))))))))

theorem charges_value (s : Stamp) (h : Basis f) (hw : TI ω) (hb : Balanced ω) :
    Models (values ω f) (charges s)
      (4*(10000000000 *
        (s.lower (cNN ω) (dNN ω) (cDiag ω) (dDiag ω) - tail s.q (transverseKernel ω))
          + s.t.cap)) := by
  obtain ⟨hx,hy,hz,ht⟩ := near_averages hw hb
  refine ((modelX (ω:=ω) h 0 s.t.x).add
      ((modelZ (ω:=ω) h 0 s.t.z).add
      ((modelX (ω:=ω) h 1 s.t.y).add
      ((modelZ (ω:=ω) h 1 s.t.v).add
      ((modelX (ω:=ω) h 2 (-s.q.third)).add
      ((modelX (ω:=ω) h 3 (-s.q.fourth)).add
      ((modelX (ω:=ω) h 4 (-s.q.fifth)).add
      ((modelX (ω:=ω) h 5 (-s.q.sixth)).add
      ((modelX (ω:=ω) h 6 (-s.q.seventh)).add
      (modelX (ω:=ω) h 7 (-s.q.eighth))))))))))).congr ?_
  simp only [hx,hy,hz,ht,Int.cast_neg,Stamp.lower,tail]
  ring

end Tape

end Mosaic
end FrustratedXXZ
