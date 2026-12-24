module

public import XXZ.RebatePauli

/-!
# The single-site torque from the four incident bonds
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Momentum

open Finset Matrix Instrument Pulse.Axis

variable {L n j : ℕ} {t K r s a b A B C D J x y z : ℝ}
  {m : ℤ} {ψ : Wave (Site L)} {q : Bool} {p : Site L} {ω : State}
  {X : Type} [Fintype X] {i j k : X} {v : Wave X} {P Q : Op X}

def bareAxis (q : Bool) (i : X) := if q then spinZ i else spinX i

def force (q : Bool) (t K : ℝ) (i j : X) :=
  if q then
    (-2*(t:ℂ)) • (Instrument.skewY i * spinX j) +
      (2*(t:ℂ)) • (spinX i * Instrument.skewY j)
  else
    (-2*(t:ℂ)) • (spinZ i * Instrument.skewY j) +
      (-(K:ℂ)) • (Instrument.skewY i * spinZ j)

theorem piece_swap (i j : X) (t K : ℝ) : piece t K (2*K) i j = piece t K (2*K) j i := by
  have he := ad_zz i j
  simp only [spinZ,adOp,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,smul_sub] at he
  have hh : hop i i * hop j j = hop j j * hop i i := by
    apply sub_eq_zero.mp
    linear_combination (norm:=abel) he
  rw [piece,piece,add_comm (hop i j),hh,add_comm (hop i i)]

theorem torque_left (hne : i ≠ j) (q : Bool) (t K : ℝ) :
    adOp (bareAxis q i) (piece t K (2*K) i j) = force q t K i j := by
  have hz (A : Op X) : adOp A 1 = 0 := by simp [adOp]
  cases q <;>
    simp only [bareAxis,force,centered_piece t K hne,ad_smul,ad_linear,ad_sub,ad_product,
      ad_xx,ad_xz,ad_xy,ad_zx,ad_zy,ad_zz,hz,Bool.false_eq_true,ite_true,ite_false,
      hne,zero_mul,mul_zero,add_zero,smul_zero,sub_zero,neg_mul] <;> module

theorem torque [DecidableEq X] (hne : i ≠ j) (q : Bool) (t K : ℝ) (k : X) :
    adOp (bareAxis q k) (piece t K (2*K) i j) =
      (if k=i then force q t K i j else 0) + (if k=j then force q t K j i else 0) := by
  by_cases hi : k=i
  · subst k
    simp [hne,torque_left hne]
  by_cases hj : k=j
  · subst k
    rw [piece_swap]
    simp [Ne.symm hne,torque_left (Ne.symm hne)]
  have hz (A : Op X) : adOp A 1 = 0 := by simp [adOp]
  cases q <;>
    simp only [bareAxis,centered_piece t K hne,ad_smul,ad_linear,ad_sub,ad_product,
      ad_xx,ad_xz,ad_xy,ad_zx,ad_zy,ad_zz,hz,Bool.false_eq_true,ite_true,ite_false,
      hi,hj,zero_mul,mul_zero,add_zero,smul_zero,sub_zero]

end XY.Square.Momentum
