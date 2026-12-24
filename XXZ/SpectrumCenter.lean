module

public import XXZ.RebateCriteria

/-!
# The off-diagonal terms in a squared local commutator
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Momentum.Spectrum

open Finset Matrix Instrument Pulse.Axis

variable {L n j : ℕ} {t K r s a b A B C D J x y z d : ℝ}
  {m : ℤ} {ψ : Wave (Site L)} {q : Bool} {p : Site L} {ω : State}

variable {X : Type} [Fintype X] {U V W P Q : Op X}

theorem skew_adjoint (i : X) : (Instrument.skewY i)ᴴ = -Instrument.skewY i := by
  simp [Instrument.skewY,conjTranspose_smul,ladder_adj,← smul_neg]

theorem zx_half (i : X) : (spinZ i)ᴴ * Instrument.skewY i = ((1/2:ℝ):ℂ) • spinX i := by
  have h : hop i i * ladder i true = ladder i true := by
    have he := ad_number i i true
    simpa [adOp,hop,← Matrix.mul_assoc,ladder_nilpotent] using he
  have he : hop i i * ladder i false = 0 := by
    simp [hop,Matrix.mul_assoc,ladder_nilpotent]
  rw [spin_adjoint]
  simp only [spinZ,Instrument.skewY,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_sub,Matrix.sub_mul,
    Matrix.one_mul,h,he,spinX]
  push_cast
  module

theorem xz_half (i : X) : (spinX i)ᴴ * Instrument.skewY i = ((1/2:ℝ):ℂ) • (-spinZ i) := by
  rw [Instrument.x_adj]
  simp only [spinX,Instrument.skewY,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_sub,Matrix.add_mul,
    ladder_nilpotent,eq_sub_of_add_eq (anti_commute i),spinZ]
  unfold hop
  push_cast
  module

theorem mixed (hu : Uᴴ * V = ((1/2:ℝ):ℂ) • W) (hw : Wᴴ = W) (hp : Pᴴ = P)
    (hq : Qᴴ = -Q) (h1 : Commute W P) (h2 : Commute W Q) :
    (U * Q)ᴴ * (V * P) + (V * P)ᴴ * (U * Q) =
      ((1/2:ℝ):ℂ) • (W * adOp P Q) := by
  have hv := congrArg Matrix.conjTranspose hu
  simp only [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_smul,
    Complex.star_def,Complex.conj_ofReal,hw] at hv
  rw [conjTranspose_mul,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,
    Matrix.mul_assoc Pᴴ,← Matrix.mul_assoc Vᴴ,hu,hv,hp,hq]
  simp only [Matrix.smul_mul,Matrix.mul_smul,neg_mul,← Matrix.mul_assoc,← h1.eq,← h2.eq,
    adOp,Matrix.mul_sub]
  module

theorem diagonal (hu : HalfSpin U) (Q : Op X) :
    (U * Q)ᴴ * (U * Q) = ((1/4:ℝ):ℂ) • (Qᴴ * Q) := by
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Uᴴ,hu,Matrix.smul_mul,
    Matrix.one_mul,Matrix.mul_smul]

theorem total (hu : HalfSpin U) (hv : HalfSpin V)
    (hm : Uᴴ * V = ((1/2:ℝ):ℂ) • W) (hw : Wᴴ = W) (hp : Pᴴ = P)
    (hq : Qᴴ = -Q) (h1 : Commute W P) (h2 : Commute W Q) (a b : ℝ) (v : Wave X) :
    mass (((a:ℂ) • (U * Q) + (b:ℂ) • (V * P)) *ᵥ v) =
      a^2/4 * mass (Q *ᵥ v) + b^2/4 * mass (P *ᵥ v) +
        a*b/2 * (ev v (W * adOp P Q)).re := by
  have he := congrArg (fun T => (ev v T).re) (mixed hm hw hp hq h1 h2)
  simp only [ev_add,Complex.add_re,ev_smul,Complex.re_ofReal_mul] at he
  rw [← Complex.ofReal_re (mass _),← ev_square]
  simp only [conjTranspose_add,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,diagonal hu,diagonal hv,
    ev_add,ev_smul,Complex.re_ofReal_mul,Complex.add_re,ev_square,Complex.ofReal_re]
  linear_combination a*b*he

end XY.Square.Momentum.Spectrum
