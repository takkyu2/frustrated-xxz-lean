module

public import XXZ.TorSpectrum

/-!
# Inverse Fourier identity for real spin structure factors including all self terms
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

def occupation (q : Bool) (ψ : Wave (Site L)) (p : Site L) :=
  mass ((transform (axis q) p) *ᵥ ψ)

theorem symm_occ (q : Bool) (ψ : Wave (Site L)) (p : Site L) :
    structureFactor q ψ p = (occupation q ψ p + occupation q ψ (-p))/2 := by
  have he := congrArg (fun A => (ev ψ A).re) (transform_pair_real q p)
  simp only [ev_add,ev_smul,Complex.add_re,Complex.re_ofReal_mul,ev_square,
    Complex.ofReal_re] at he
  unfold structureFactor occupation value
  rw [he]
  ring

theorem inverse (q : Bool) (ψ : Wave (Site L)) (u : Site L) :
    ∑ p, (tone p u).re * structureFactor q ψ p =
      ∑ i, (ev ψ (axis q i * axis q (i+u))).re := by
  have ht := congrArg (fun A => (ev ψ A).re) (transform_gram (axis q) (axis q) u)
  simp only [ev_sum,Complex.re_sum,ev_smul,ev_square,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,mul_zero,sub_zero,Complex.conj_re,adj] at ht
  have hn : ∑ p, (tone p u).re * occupation q ψ p =
      ∑ p, (tone p u).re * occupation q ψ (-p) := by
    rw [← Equiv.sum_comp (Equiv.neg (Site L)) (fun p => (tone p u).re * occupation q ψ p)]
    simp only [Equiv.neg_apply,neg_tone,Complex.conj_re]
  simp only [symm_occ,← mul_div_assoc,mul_add,← sum_div,sum_add_distrib,← hn,
    add_self_div_two]
  exact ht

end Momentum

end XY.Square
