module

public import XXZ.TorField

/-!
# Gaussian domination as a Hessian bound at every lattice momentum
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Momentum

open Finset Real

open Matrix Instrument Pulse.Axis

variable {L : ℕ} {p : Site L} {t K r s d A B : ℝ} {ψ : Wave (Site L)} {q : Bool}
  {u v : Site L → ℝ}

def sample (q : Bool) (u : Site L → ℝ) := Instrument.mode (axis q) u
def strength (q : Bool) (t K d : ℝ) := Instrument.weight q t K * d

theorem sample_adj (q : Bool) (u : Site L → ℝ) : (sample q u)ᴴ = sample q u :=
  Instrument.mode_adj (adj q) u

theorem probe (hl : Even (L+3)) (ht : 0 ≤ t) (hk : 0 ≤ K)
    (hg : Ground t K (2*K) L ψ) (h : eig u d) (hd : 0 ≤ d) (q : Bool) :
    Perturbation (shifted t K (2*K) (energy t K (2*K) L ψ) L)
      ((strength q t K d:ℂ) • sample q u)
      (((strength q t K d * ∑ x, u x * u x:ℝ):ℂ) • (1:Op (Site L))) := by
  refine Eventually.of_forall fun s => ?_
  let D := strength q t K d
  let R := D * ∑ x, u x * u x
  let H := shifted t K (2*K) (energy t K (2*K) L ψ) L
  let B := (D:ℂ) • sample q u
  let C := (R:ℂ) • (1 : Op (Site L))
  have hv : Lower (H - (s:ℂ) • B + (bend s:ℂ) • C) := by
    apply Lower.normalize
    intro φ hφ
    rw [ev_add,ev_sub,ev_smul,ev_smul,Complex.add_re,Complex.sub_re,Complex.re_ofReal_mul,
      Complex.re_ofReal_mul]
    unfold H
    rw [ev_shifted,hφ,mul_one]
    have hi := Mirror.gaussian ht hk hl hφ
    rw [hg.pressure,neg_div,neg_neg,div_mul_cancel₀ _ (volume_pos L).ne'] at hi
    have hu := (mul_le_mul_of_nonneg_left (h.charge (mean q φ) s)
      (div_nonneg (wpos q ht hk) (by norm_num : (0:ℝ) ≤ 2))).trans
      (split_cost hl ht hk q φ)
    have hr : 0 ≤ R := mul_nonneg (mul_nonneg (wpos q ht hk) hd)
      (sum_nonneg fun _ _ => mul_self_nonneg _)
    have hb : s^2 / 2 ≤ bend s := by
      unfold bend
      linarith [mul_nonneg (abs_nonneg s) (sq_nonneg s)]
    have hz := mul_le_mul_of_nonneg_right hb hr
    unfold C R sample
    unfold R at hz
    unfold D strength at hz ⊢
    rw [ev_smul,ev_smul,ev_one,hφ,Complex.re_ofReal_mul,Complex.re_ofReal_mul,
      Complex.ofReal_re,pullback]
    linarith only [hu,hz,hi]
  intro φ
  have hh := hv φ
  simpa only [ev_add,ev_sub,ev_smul,Complex.add_re,Complex.sub_re,Complex.re_ofReal_mul,
    H,B,C,R,D] using hh

end Momentum

end XY.Square
