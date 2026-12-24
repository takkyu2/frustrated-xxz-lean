module

public import XXZ.RebateMass

/-!
# Half-spin operators and the commutators of one bond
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

def HalfSpin (P : Op X) := Pᴴ * P = ((1/4:ℝ):ℂ) • (1 : Op X)

theorem half_x (i : X) : HalfSpin (spinX i) := by
  rw [HalfSpin,Instrument.x_adj]
  simp only [spinX,Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,
    ladder_nilpotent,zero_add,add_zero]
  rw [← smul_add,smul_smul,← hop,anti_commute]
  norm_num

theorem half_z (i : X) : HalfSpin (spinZ i) := by
  rw [HalfSpin,spin_adjoint]
  simp only [spinZ,Matrix.sub_mul,Matrix.mul_sub,number_square,Matrix.mul_smul,
    Matrix.smul_mul,Matrix.one_mul,Matrix.mul_one]
  push_cast
  module

theorem HalfSpin.mass (h : HalfSpin P) (v : Wave X) :
    XY.mass (P *ᵥ v) = XY.mass v / 4 := by
  rw [← Complex.ofReal_re (XY.mass _),← ev_square,h,ev_smul,ev_one,Complex.re_ofReal_mul,
    Complex.ofReal_re]
  ring

theorem ad_zx [DecidableEq X] (i j : X) :
    adOp (spinZ i) (spinX j) = if i = j then Instrument.skewY j else 0 := by
  rw [ad_swap,ad_xz]
  by_cases h : i = j
  · simp [h]
  simp [h,Ne.symm h]

theorem ad_zy [DecidableEq X] (i j : X) :
    adOp (spinZ i) (Instrument.skewY j) = if i = j then spinX j else 0 := by
  rw [spinZ,sub_ad,smul_ad,show adOp (1 : Op X) (Instrument.skewY j) = 0 by simp [adOp],
    smul_zero,sub_zero,Instrument.skewY,ad_smul,ad_sub,ad_number,ad_number]
  split <;> simp_all [spinX,sub_eq_add_neg,add_comm]

theorem ad_zz (i j : X) : adOp (spinZ i) (spinZ j) = 0 := by
  simp only [spinZ,sub_ad,ad_sub,smul_ad,ad_smul]
  have he : adOp (hop i i) (hop j j) = 0 := by
    by_cases h : i = j
    · simp [adOp,h]
    rw [show hop j j = ladder j true * ladder j false from rfl,ad_product,
      ad_number,ad_number,ite_eq_right h,ite_eq_right h,zero_mul,mul_zero,add_zero]
  rw [he]
  simp [adOp]

end XY.Square.Momentum
