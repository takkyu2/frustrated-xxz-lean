module

public import J1J2.MosaicReceipt
public import J1J2.MosaicSpool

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

variable {b : Book} {f : Idx → View} (p : ℕ → Rod) (c : Grid w)
    (d r : ℕ) (h q : Stacks)

def srcPay (i : ℕ) := -2 * stackDot r q h i (c.addr (p i).src).val
def dstPay (i : ℕ) := 2 * stackDot r q h i (c.addr (p i).dst).val
def jointPay (i j : ℕ) := stackDot r q q i j * (p i).signs (p j)

def response (b : Book) :=
  many (fun i => (useTag b (p i).xx (srcPay p c r h q i)).add
    (useTag b (p i).zz (dstPay p c r h q i))) d

def covariance (b : Book) :=
  many (fun i => many (fun j =>
    useTag b ((p i).tag.join (p j).tag) (jointPay p r q i j)) d) d

def packets (b : Book) := (response p c d r h q b).add (covariance p d r q b)

def rods (p : ℕ → Rod) (d : ℕ) (i : Fin d) := p i.val

theorem packets_model (hh : b.audit f) (hw : TI ω) (hb : Balanced ω) :
    Models (values ω f) (packets p c d r h q b)
      (c.receipt (rods p d) r h q ω) := by
  unfold packets Grid.receipt
  apply Models.add
  · exact many_model (g:=fun i => ((srcPay p c r h q i:ℝ) * signal ω (p i).xx +
        (dstPay p c r h q i:ℝ) * signal ω (p i).zz))
      (fun i _ => (tag_model hh hw hb _ _).add (tag_model hh hw hb _ _))
  · let g := fun i j => (jointPay p r q i j:ℝ)*signal ω ((p i).tag.join (p j).tag)
    exact many_model (g:=fun i => ∑ j : Fin d, g i j.val)
      (fun i _ => many_model (g:=g i) (fun _ _ => tag_model hh hw hb _ _))

end Tape

end Mosaic
end FrustratedXXZ
