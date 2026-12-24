module

public import J1J2.MosaicSpace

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


structure Rod where
  src : Node
  dst : Node
  ne : src ≠ dst

variable {D : Type} [Fintype D]

def Rod.tag (b : Rod) := pairTag b.src b.dst

def Rod.op (b : Rod) := Auxiliary.bond b.src b.dst

theorem Rod.tag_eq (b : Rod) : b.tag.op 13 = b.op := bond_op _ _ b.ne

theorem relabel_ladder (e : X ↪ Y) (x : X) (b : Bool) :
    extendOp e (ladder x b) = ladder (e x) b := by
  simpa using extend_word e [(x,b)]

theorem relabel_bond (e : X ↪ Y) (x y : X) :
    extendOp e (Auxiliary.bond x y) = Auxiliary.bond (e x) (e y) := by
  simp only [Auxiliary.bond,Instrument.skewY,spinZ,XY.hop,extend_smul,extend_mul,
    extend_sub,relabel_ladder,extend_one]

def noise (m : Table Node) (x y : Rod) := (moment m (x.opᴴ * y.op)).re

namespace Grid

variable (c : Grid w) (b : D → Rod) (θ : Fin 8)

theorem variance_eq (hw : TI ω) (v : D → ℝ) :
    covariance ω (c.box θ) (fun i => c.addr (b i).src) (fun i => c.addr (b i).dst) v =
      ∑ i, ∑ j, v i * v j * noise (pull (place θ) ω) (b i) (b j) := by
  have he : c.addr.trans (c.box θ) = place θ :=
    Function.Embedding.ext (fun i => c.at_site θ i)
  have hh (A : Op Node) :
      moment (pull (place θ) ω) A = moment (pull (c.box θ) ω) (extendOp c.addr A) := by
    rw [(hw.1.valid.rep (c.box θ)).embedded]
    change moment _ _ = moment (pull c.addr (pull (c.box θ) ω)) A
    rw [pull_comp,he]
  simp only [covariance,noise,hh,extend_mul,extend_adj,Rod.op,relabel_bond,readout]

def crossAt (c : Grid w) (x : Rod) (u : Fin (Count w) → ℝ) (ω : State) (θ : Fin 8) :=
  let offset := place θ x.dst-place θ x.src
  (-4)*u (c.addr x.src) * transverseKernel ω offset +
   4*u (c.addr x.dst) * zPair ω offset

theorem cross_eq (hb : Balanced ω) (u : Fin (Count w) → ℝ) (v : D → ℝ) :
    coupling ω (c.box θ ∘ id)
      (c.box θ ∘ fun i => c.addr (b i).src) (c.box θ ∘ fun i => c.addr (b i).dst) u v =
    ∑ i, v i * c.crossAt (b i) u ω θ := by
  unfold coupling
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have hn : 0 ≠ place θ (b i).dst-place θ (b i).src :=
    (sub_ne_zero.mpr ((place θ).injective.ne (b i).ne.symm)).symm
  have hy := (hb _ hn).2.trans (hb _ hn).1.symm
  simp only [Function.comp_apply,id_eq,Auxiliary.response,(c.box θ).injective.eq_iff]
  simp only [at_site,hy,
    crossAt,mul_add,mul_ite,mul_zero,sum_add_distrib,sum_ite_eq',mem_univ,ite_true]
  ring

theorem spoke (hw : TI ω) (hb : Balanced ω) (u : Fin (Count w) → ℝ) (v : D → ℝ) :
    (∑ i, v i * c.crossAt (b i) u ω θ) -
    (∑ i, ∑ j, v i * v j * noise (pull (place θ) ω) (b i) (b j)) ≤
      shape (transverseKernel ω) (c.box θ) u := by
  have h := Auxiliary.packet hw (c.box θ) id (fun i => c.addr (b i).src)
    (fun i => c.addr (b i).dst) (fun i => c.addr.injective.ne (b i).ne) u v
  rw [c.cross_eq b θ hb,c.variance_eq b θ hw] at h
  exact h

end Grid

end Mosaic
end FrustratedXXZ
