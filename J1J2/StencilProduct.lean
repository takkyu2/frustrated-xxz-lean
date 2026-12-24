module

public import J1J2.StencilPosition

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Stencil

open TorusFee TorusFee.Harmonic

variable {r n m w : ℕ} {B t : ℤ}

abbrev Stacks := ℕ → ℕ → ℤ
abbrev Samples := ℕ → ℤ

abbrev PairIndex (w r : ℕ) := Fin r × Fin (Count w) × Fin (Count w)

def summand (a b : Stacks) (k : PairIndex w r) :=
  a k.1.val k.2.1.val * b k.1.val k.2.2.val

def binPos (k : PairIndex w r) := which k.2.1 k.2.2

def encode (w r width : ℕ) (a b : Stacks) :=
  foldZ (fun i => put width (prev w) (a i) (Count w) *
    put width (pos w) (b i) (Count w)) r

theorem encode_eq (w r width : ℕ) (a b : Stacks) :
    encode w r width a b =
      ∑ k : PairIndex w r, summand a b k * ((2:ℤ)^width)^(binPos k).val := by
  simp only [encode,fold_sum,put_eq,Fintype.sum_prod_type,summand,binPos,which,pow_add]
  refine sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  exact sum_congr rfl fun _ _ => by ring

def matchAt (w r width : ℕ) (a b : Stacks) (c : Samples) :=
  encode w r width a b == put width id c (Slots w)

def bounded (w r : ℕ) (t : ℤ) (a : Stacks) :=
  through r fun k => through (Count w) fun i => decide (|a k i| ≤ t)

def guard (w r width : ℕ) (t : ℤ) (c : Samples) :=
  through (Slots w - 1) fun j => decide (|c j| + ((r:ℤ)*(Count w * Count w))*(t*t) < (2:ℤ)^width)

variable {width : ℕ} {a b : Stacks} {c : Samples}

theorem bounded_at (h : bounded w r t a) (k : Fin r) (i : Fin (Count w)) :
    |a k.val i.val| ≤ t :=
  of_decide_eq_true (through_at (through_at h k.isLt.le) i.isLt.le)

structure Matches (w r width : ℕ) (t : ℤ) (a b : Stacks) (c : Samples) : Prop where
  first : bounded w r t a
  second : bounded w r t b
  digits : guard w r width t c
  code : matchAt w r width a b c

theorem Matches.collect_eq (h : Matches w r width t a b c) :
    collect (summand (w:=w) (r:=r) a b) binPos = fun i => c i.val := by
  apply verify (t:=t*t) (B:=(2:ℤ)^width) _ (by positivity)
  · intro i
    rw [summand,abs_mul]
    have ha := bounded_at h.first i.1 i.2.1
    exact mul_le_mul ha (bounded_at h.second i.1 i.2.2) (abs_nonneg _) ((abs_nonneg _).trans ha)
  · intro j
    have hj : j.val ≤ Slots w - 1 := by omega
    have ht := through_at h.digits hj
    simp only [decide_eq_true_eq] at ht
    simpa only [PairIndex,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] using ht
  rw [← encode_eq,← show put width id c (Slots w) =
    ∑ j : Fin (Slots w), c j.val * ((2:ℤ)^width)^j.val from put_eq _ id c _]
  exact beq_iff_eq.mp h.code

end Stencil
end FrustratedXXZ
