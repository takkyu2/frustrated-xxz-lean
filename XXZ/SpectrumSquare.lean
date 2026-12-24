module

public import XXZ.SpectrumRays

/-!
# Exact squared torque, with the mixed term retained in both components
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Momentum.Spectrum

open Finset Matrix Instrument Pulse.Axis

variable {L n j : ℕ} {t K r s a b A B C D J x y z d : ℝ}
  {m : ℤ} {ψ : Wave (Site L)} {q : Bool} {p : Site L} {ω : State}

theorem torque_x (hg : Ground t K (2*K) L ψ) (i : Site L)
    (hi : Function.Injective (starAt i)) :
    second (axis false i) (liftCost t K ψ) ψ =
      (2*t)^2/4 * mass (arms Instrument.skewY i *ᵥ ψ) +
        K^2/4 * mass (arms spinZ i *ᵥ ψ) +
          2*t*K/2 * (ev ψ (spinX i * arms spinX i)).re := by
  have h1 : Commute (spinX i) (arms spinZ i) :=
    arm_comm i fun j hj => by rw [ad_xz,ite_eq_right hj]
  have h2 : Commute (spinX i) (arms Instrument.skewY i) :=
    arm_comm i fun j hj => by rw [ad_xy,ite_eq_right hj]
  have he := total (half_z i) (skew_square i) (zx_half i) (Instrument.x_adj i)
    (arm_adj spin_adjoint i) (arm_skew i) h1 h2 (-(2*t)) (-K) ψ
  rw [arm_ad (R:=spinX) hi ad_zy] at he
  rw [second_local hg,as_arms]
  simp only [force,Bool.false_eq_true,ite_false,sum_add_distrib,← smul_sum,← mul_sum,neg_mul]
  simp only [arms,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_ofNat,neg_sq,neg_mul,
    neg_neg,mul_neg] at he
  exact he

theorem torque_z (hg : Ground t K (2*K) L ψ) (i : Site L)
    (hi : Function.Injective (starAt i)) :
    second (axis true i) (liftCost t K ψ) ψ =
      (2*t)^2/4 * mass (arms Instrument.skewY i *ᵥ ψ) +
        (2*t)^2/4 * mass (arms spinX i *ᵥ ψ) -
          (2*t)^2/2 * (ev ψ (spinZ i * arms spinZ i)).re := by
  have h1 : Commute (spinZ i) (arms spinX i) :=
    arm_comm i fun j hj => by rw [ad_zx,ite_eq_right hj]
  have h2 : Commute (spinZ i) (arms Instrument.skewY i) :=
    arm_comm i fun j hj => by rw [ad_zy,ite_eq_right hj]
  have he := total (half_x i) (skew_square i) (xz_half i) (by rw [conjTranspose_neg,spin_adjoint])
    (arm_adj Instrument.x_adj i) (arm_skew i) h1.neg_left h2.neg_left (2*t) (-(2*t)) ψ
  rw [arm_ad (R:=fun j => -spinZ j) hi ad_xy] at he
  rw [second_local hg,as_arms]
  simp only [force,ite_true,sum_add_distrib,← smul_sum,← mul_sum,neg_mul]
  simp only [arms,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_ofNat,neg_sq,neg_mul,
    neg_neg,mul_neg,sum_neg_distrib] at he
  rw [add_comm _ ((2*(t:ℂ)) • _),he]
  unfold arms
  ring

end XY.Square.Momentum.Spectrum
