module

public import J1J2.SeamWord
public import J1J2.SeamError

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


variable {X : Type} [Fintype X] {m v : Table X}

theorem paired_moment (hm : Rep m) (hv : Rep v) (A B : Op X) :
    moment (productState m v) (extendOp (layer _ false) A * extendOp (layer _ true) B) =
      moment m A * moment v B := by
  have he (w z : Word X) :
      moment (productState m v) (extendOp (layer _ false) (wordOp w) *
        extendOp (layer _ true) (wordOp z)) = m w * v z := by
    rw [extend_word,extend_word,← wordOp_append,(tensor_rep hm hv).word,productState]
    have hs (b : Bool) (p q : Word (X × Bool)) :
        selectW b (p++q) = selectW b p ++ selectW b q := List.filterMap_append
    simp [hs,selectW_layer]
  conv_lhs => rw [matrix_expansion A,matrix_expansion B]
  simp only [extend_sum,extend_smul,Finset.sum_mul,Finset.mul_sum,Matrix.smul_mul,
    Matrix.mul_smul,moment_sum,moment_smul,he]
  simp only [moment,Finset.mul_sum]
  simp only [Finset.sum_mul]
  simp only [mul_assoc,mul_comm,mul_left_comm]

def keep (b : Bool) (w : Signal (X × Bool)) : Signal X :=
  w.filterMap fun a => if a.1.2 = b then some (a.1.1,a.2) else none

theorem lift_pulse (i : X) (c : Letter) (b : Bool) :
    extendOp (layer X b) (pulse i c) = pulse (i,b) c := by
  cases c <;> simp only [pulse,lift_x,lift_y,lift_z,layer_apply]

theorem split_signal (w : Signal (X × Bool)) : transmit w =
    extendOp (layer X false) (transmit (keep false w)) *
      extendOp (layer X true) (transmit (keep true w)) := by
  induction w with
  | nil => simp [keep,transmit]
  | cons a w ih =>
    obtain ⟨⟨i,b⟩,c⟩ := a
    have hc : Commute (pulse (i,true) c)
        (extendOp (layer X false) (transmit (keep false w))) := by
      rw [← lift_pulse]
      apply disjoint_commute
      simp
    cases b
    · rw [transmit,ih]
      simp [keep,transmit,extend_mul,lift_pulse,Matrix.mul_assoc]
    · rw [transmit,ih,← Matrix.mul_assoc,hc.eq]
      simp [keep,transmit,extend_mul,lift_pulse,Matrix.mul_assoc]

theorem split_moment (hm : Rep m) (hv : Rep v) (w : Signal (X × Bool)) :
    moment (productState m v) (transmit w) =
      moment m (transmit (keep false w)) * moment v (transmit (keep true w)) := by
  rw [split_signal,paired_moment hm hv]

end Seam

end FrustratedXXZ
