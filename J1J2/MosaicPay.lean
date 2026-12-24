module

public import J1J2.MosaicBill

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

/-- Both the constant offset and the roundoff of the Gram factorization
are debited before using the covariance inequality. -/
def account (p : ℕ → Rod) (G : Grid w) (d r : ℕ) (h q : Stacks) (b : Book)
    (s : Stamp) (u : Tree) (err : ℕ) :=
  (((sheet b u).add (single 0 ((err:ℤ)*2^13 - 32*18446744073709551616*s.t.cap))).add
    ((charges s).scale (8*18446744073709551616))).add
    ((packets p G d r h q b).scale (-160000000000))

variable {b : Book} {f : Idx → View}
    {p : ℕ → Rod} {d r : ℕ} {h q : Stacks} {s : Stamp} {u : Tree} {err : ℕ}
    {v : Stencil.Frame} {G : Grid v.w}

theorem allowance (hc : Basis f) (he : b.audit f) (hp : PositiveBlock u.list err)
    (hv : v.s = 4294967296)
    (hu : (account p G d r h q b s u err).closed)
    (hw : TI ω) (hb : Balanced ω) (hs : XY.Symmetric ω) :
    s.lower (cNN ω) (dNN ω) (cDiag ω) (dDiag ω) ≤
    tail s.q (transverseKernel ω) + v.spare r h (transverseKernel ω) := by
  have h0 := (sheet_model he hw hb u).add
    (model0 hc ((err:ℤ)*2^13 - 32*18446744073709551616*s.t.cap))
  have h1 := h0.add ((charges_value s hc hw hb).scale (8*18446744073709551616))
  have h2 := (h1.add ((packets_model p G d r h q he hw hb).scale (-160000000000))).check hu
  have h3 := Grid.receipt_bound (rods p d) r h q (v:=v) G (by rw [hv]; norm_num) hw hb
  rw [hv] at h3
  push_cast at h2 h3
  linarith only [h2,h3,hp ω hw hs]

theorem pay {j : Bank} {width : ℕ} {a : ℤ} {m : Samples}
    (hc : Basis f) (he : b.audit f) (hp : PositiveBlock u.list err)
    (hv : v.s = 4294967296) (hz : Stencil.total v.w v.ab = s.mass)
    (hu : (account p G d r h q b s u err).closed)
    (ht : v.Checked j s.fee) (hj : j.Ready)
    (hm : Matches v.w r width a h h m)
    (hf : (v.remove m).Covers s.q) (hd : 4 ≤ v.w) :
    s.BaseBound := by
  intro K g ω hk hk' hg hg' hw hb hs
  have h0 := Stencil.Frame.trace_with_spare ht hj hm hf hd hk hk' hg hg' hw hb
  have h1 := allowance (v:=v) hc he hp hv hu hw.1 hb hs
  have hμ : v.weight = s.mu := by
    rw [Stencil.Frame.weight,hz,hv,Stamp.mu]
    norm_num
  rw [hμ,trace_eq s.q hw.1 hb] at h0
  exact le_trans (sub_le_sub (add_le_add le_rfl h1) le_rfl)
    (by simpa [add_assoc] using h0)

end Tape

end Mosaic
end FrustratedXXZ
