module

public import XXZ.RebateBond
public import XXZ.RebateApply

/-!
# Second moment per site from incident half-spin pairs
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

theorem half_pair (hP : HalfSpin P) (hQ : HalfSpin Q) (hv : mass v = 1) :
    mass ((P * Q) *ᵥ v) = 1/16 := by
  rw [← mulVec_mulVec,hP.mass,hQ.mass,hv]
  norm_num

theorem mass_pair {u v : Wave X} (ha : mass u = 1/16) (hb : mass v = 1/16) (a b : ℝ) :
    mass ((a:ℂ) • u + (b:ℂ) • v) ≤ (|a|+|b|)^2 / 16 := by
  have hh : (br ((a:ℂ) • u) ((b:ℂ) • v)).re ≤ |a| * |b|/16 := by
    refine (Complex.re_le_norm _).trans ?_
    rw [smul_br,br_smul,Complex.conj_ofReal,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs]
    have hd := Time.bound u v
    rw [ha,hb,← sq,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/16)] at hd
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd (abs_nonneg b))
      (abs_nonneg a)).trans_eq (by ring)
  rw [← Complex.ofReal_re (mass _),← br_self,br_add,add_br,add_br,br_self,br_self,
    Complex.add_re,Complex.add_re,Complex.add_re,br_re_flip ((b:ℂ) • v) _,
    Complex.ofReal_re,Complex.ofReal_re,mass_smul,mass_smul,ha,hb,Complex.norm_real,
    Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs]
  linarith

def spinPrice (q : Bool) (t K : ℝ) := if q then 4*t else 2*t+K

theorem force_bound (ht : 0 < t) (hk : 0 ≤ K) (hv : mass v = 1) (q : Bool) (i j : X) :
    mass (force q t K i j *ᵥ v) ≤ spinPrice q t K ^ 2/16 := by
  have hy (i : X) : HalfSpin (Instrument.skewY i) := skew_square i
  cases q
  · have h := mass_pair (half_pair (half_z i) (hy j) hv) (half_pair (hy i) (half_z j) hv)
      (-2*t) (-K)
    simpa only [force,spinPrice,Bool.false_eq_true,ite_false,Matrix.add_mulVec,Matrix.smul_mulVec,
      Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_ofNat,abs_mul,abs_neg,
      abs_of_nonneg ht.le,abs_of_nonneg hk,abs_of_pos (by norm_num : (0:ℝ)<2)] using h
  have h := mass_pair (half_pair (hy i) (half_x j) hv) (half_pair (half_x i) (hy j) hv)
    (-2*t) (2*t)
  simpa only [force,spinPrice,ite_true,Matrix.add_mulVec,Matrix.smul_mulVec,
    Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_ofNat,abs_mul,abs_neg,
    abs_of_nonneg ht.le,abs_of_pos (by norm_num : (0:ℝ)<2),
    show 2*t+2*t=4*t by ring] using h

end XY.Square.Momentum
