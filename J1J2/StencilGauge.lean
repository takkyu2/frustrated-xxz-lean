module

public import J1J2.StencilGather

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Stencil

open TorusFee TorusFee.Harmonic

variable {r n m w : ℕ} {B t : ℤ}

variable {width : ℕ} {a b : Stacks} {c : Samples} {s : ℝ} {ω : State}


def point (w i j : ℕ) (u : ℤ) (k : ℕ) := bif Nat.beq k (pack w (w+i) (w+j)) then u else 0

theorem weigh_point (w : ℕ) (i j : ℕ) (u : ℤ) (f : Cell → ℝ) (hi : i ≤ w) (hj : j ≤ w) :
    weigh w (point w i j u) f = u*f (i,j) := by
  have hi' : w+i < span w := by unfold span; omega
  have hj' : w+j < span w := by unfold span; omega
  let k : Fin (Slots w) := ⟨_,pack_short hi' hj'⟩
  rw [weigh,Fintype.sum_eq_single k]
  · simp only [k,point,Nat.beq_refl,Bool.cond_true,pack_ray hj',Nat.cast_add,
      add_sub_cancel_left]
  intro x hx
  have he : Nat.beq x.val (pack w (w+i) (w+j)) = false := by
    apply Bool.eq_false_iff.mpr
    exact fun h => hx (Fin.ext (Nat.eq_of_beq_eq_true h))
  simp [point,he]

def combine (a b : Samples) (i : ℕ) := a i + b i
def scaleBy (u : ℤ) (a : Samples) (i : ℕ) := u*a i

theorem weigh_combine (w : ℕ) (a b : Samples) (f : Cell → ℝ) :
    weigh w (combine a b) f = weigh w a f + weigh w b f := by
  simp only [weigh,combine,Int.cast_add,add_mul,sum_add_distrib]

theorem weigh_scale (w : ℕ) (u : ℤ) (a : Samples) (f : Cell → ℝ) :
    weigh w (scaleBy u a) f = (u:ℝ)*weigh w a f := by
  simp only [weigh,scaleBy,Int.cast_mul,mul_assoc,Finset.mul_sum]

structure Trace where
  zero : ℤ
  first : ℤ
  second : ℤ
  third : ℤ
  fourth : ℤ
  fifth : ℤ
  sixth : ℤ
  seventh : ℤ
  eighth : ℤ

namespace Trace

variable (t : Trace)

def mask (w : ℕ) :=
  combine (point w 0 0 t.zero) <|
  combine (point w 1 0 t.first) <|
  combine (point w 1 1 t.second) <|
  combine (point w 2 0 t.third) <|
  combine (point w 2 1 t.fourth) <|
  combine (point w 2 2 t.fifth) <|
  combine (point w 3 0 t.sixth) <|
  combine (point w 3 1 t.seventh) <|
  point w 4 0 t.eighth

def readout (f : Cell → ℝ) :=
  (t.zero:ℝ)*f (0,0) +
  (t.first:ℝ)*f (1,0) +
  (t.second:ℝ)*f (1,1) +
  (t.third:ℝ)*f (2,0) +
  (t.fourth:ℝ)*f (2,1) +
  (t.fifth:ℝ)*f (2,2) +
  (t.sixth:ℝ)*f (3,0) +
  (t.seventh:ℝ)*f (3,1) +
  (t.eighth:ℝ)*f (4,0)

theorem weigh_mask (hw : 4 ≤ w) (f : Cell → ℝ) :
    weigh w (t.mask w) f = t.readout f := by
  simp only [mask,weigh_combine,readout]
  rw [weigh_point w 0 0 _ _ (by omega) (by omega)]
  rw [weigh_point w 1 0 _ _ (by omega) (by omega)]
  rw [weigh_point w 1 1 _ _ (by omega) (by omega)]
  rw [weigh_point w 2 0 _ _ (by omega) (by omega)]
  rw [weigh_point w 2 1 _ _ (by omega) (by omega)]
  rw [weigh_point w 2 2 _ _ (by omega) (by omega)]
  rw [weigh_point w 3 0 _ _ (by omega) (by omega)]
  rw [weigh_point w 3 1 _ _ (by omega) (by omega)]
  rw [weigh_point w 4 0 _ _ (by omega) (by omega)]
  push_cast
  ring

end Trace

end Stencil
end FrustratedXXZ
