module

public import J1J2.MosaicNeutral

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


def measurement (m : Table (Fin n)) (a : Term) :=
  (a.weight:ℝ) * (moment m (a.tag.op n)).re

def total (m : Table (Fin n)) (l : Series) := (l.map (measurement m)).sum

def inspect (l : Series) (n : ℕ) : RealOp (Fin n) := Matrix.of fun σ τ => (raw l σ τ:ℝ)

theorem received (l : Series) (m : Table (Fin n)) :
    Sector.expect m (inspect l n) = total m l := by
  induction l with
  | nil => simp [inspect,raw,Sector.expect,total]
  | cons a l ih =>
    have hi : inspect (a::l) n =
        Matrix.of (fun σ τ => (Term.price σ τ a:ℝ)) + inspect l n := by
      ext σ τ
      simp [inspect,raw]
    rw [hi,Sector.expect_add,ih,show total m (a::l)=measurement m a+total m l from rfl]
    congr 1
    simp only [Sector.expect,Matrix.of_apply,Term.price,Int.cast_mul,Sector.corr,
      Diag.entry,measurement,moment,Complex.re_sum,Mask.op,Complex.mul_re,
      Complex.intCast_re,Complex.intCast_im,zero_mul,sub_zero,Finset.mul_sum,mul_assoc]

theorem projected {l : Series} {A : Form n} (ha : A.cell = cell l)
    (h : XY.Symmetric ω) (e : Fin n ↪ Cell) :
    Sector.expect (pull e ω) A.eval = total (pull e ω) l := by
  rw [← received,Sector.expect,Sector.expect]
  refine sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => ?_
  rw [Form.eval,inspect,Matrix.of_apply,Matrix.of_apply,ha,cell]
  split
  · rfl
  next hn => simp only [Sector.corr,entry_zero h e hn,Complex.zero_re,mul_zero]

theorem evaluate {l : Series} {A : Form n} {c : Catalogue n} (ha : A.cell = cell l)
    (h : Sound A) (hc : Covers c)
    (hv : ∀ q ≤ n/2, Respects (c.frame q) A.cell)
    (hp : ∀ q ≤ n/2, ∀ s : Bits, Close (· < c.size q) (small c A.cell q s) A.err)
    (hw : TI ω) (hs : XY.Symmetric ω) (e : Fin n ↪ Cell) :
    -(A.err:ℝ)*2^n ≤ total (pull e ω) l := by
  rw [← projected ha hs]
  exact h.certify hc hv hp (hw.1 _ e)

end Mosaic
end FrustratedXXZ
