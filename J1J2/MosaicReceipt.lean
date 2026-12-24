module

public import J1J2.MosaicPayoff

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


def stackDot (r : ℕ) (u v : Stacks) (i j : ℕ) :=
  foldZ (fun l => u l i * v l j) r

namespace Grid

variable (c : Grid w) (b : Fin d → Rod) (r : ℕ) (h q : Stacks)

def takeX (i : Fin d) := -2 * stackDot r q h i.val (c.addr (b i).src).val
def takeZ (i : Fin d) :=  2 * stackDot r q h i.val (c.addr (b i).dst).val

def combine (i j : Fin d) := stackDot r q q i.val j.val * (b i).signs (b j)

def receipt (ω : State) :=
  (∑ i, ((c.takeX b r h q i:ℝ) * signal ω (b i).xx +
        (c.takeZ b r h q i:ℝ) * signal ω (b i).zz)) +
  ∑ i, ∑ j, (combine b r q i j:ℝ) * signal ω ((b i).tag.join (b j).tag)

def shares (s : ℝ) (q : Stacks) (u : Fin r) (i : Fin d) := (q u.val i.val : ℝ)/s

theorem swap_three {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (u : α → β → γ → ℝ) :
    (∑ i, ∑ j, ∑ k, u i j k) = ∑ j, ∑ k, ∑ i, u i j k := by
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_comm

theorem receipt_eq {s : ℝ} (hs : s ≠ 0) (ω : State) :
    c.receipt b r h q ω =
    s^2 * ∑ l, c.payoff b (taps w r s h l) (shares r s q l) ω := by
  unfold receipt payoff
  rw [Finset.sum_add_distrib (s:=univ) (f:=fun l => ∑ i,
        shares r s q l i * (-2 * taps w r s h l (c.addr (b i).src) * signal ω (b i).xx +
        2 * taps w r s h l (c.addr (b i).dst) * signal ω (b i).zz)),mul_add]
  congr 1
  · rw [sum_comm]
    simp only [takeX,takeZ,stackDot,Stencil.fold_sum,Int.cast_mul,Int.cast_neg,Int.cast_ofNat,
      Int.cast_sum,Finset.mul_sum,Finset.sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    unfold taps shares
    field_simp
  · rw [swap_three]
    simp only [combine,stackDot,Stencil.fold_sum,Int.cast_mul,Int.cast_sum,Finset.mul_sum,Finset.sum_mul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
    unfold shares
    field_simp

theorem receipt_bound {v : Stencil.Frame} (G : Grid v.w)
    (hs : (v.s:ℝ) ≠ 0) (hw : TI ω) (hb : Balanced ω) :
    G.receipt b r h q ω ≤ 2*v.s^2*v.spare r h (transverseKernel ω) := by
  rw [G.receipt_eq b r h q hs]
  refine (mul_le_mul_of_nonneg_left
    (G.aggregate b hw hb (taps v.w r v.s h) (shares r v.s q)) (sq_nonneg _)).trans_eq ?_
  unfold Stencil.Frame.spare
  ring

end Grid

end Mosaic
end FrustratedXXZ
