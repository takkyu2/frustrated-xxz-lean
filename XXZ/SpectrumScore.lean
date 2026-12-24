module

public import XXZ.SpectrumFit

/-!
# Summing a quadratic trial over the torus with a fixed number eigenvector
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Momentum.Spectrum

open Finset Matrix Instrument Pulse.Axis

variable {L n j : ℕ} {t K r s a b A B C D J x y z d : ℝ}
  {m : ℤ} {ψ : Wave (Site L)} {q : Bool} {p : Site L} {ω : State}

variable {P Q : Trial} {k : Bool}

theorem one (hf : Fits P q k j) (hl : Even (L+3)) (ht : 0 < t)
    (hg : Ground t K (2*K) L ψ) (hn : HasCount m ψ) (hd : K = 2*t*d) (p : Site L) :
    4 * (base q d (inBox L ψ) * P.y (gamma p) + tilt q d (inBox L ψ) * (P.y (gamma p)*gamma p)) ≤
      P.α * structureFactor q ψ p - P.u * (gamma p * structureFactor q ψ p) -
      P.c * (gamma p ^ 2 * structureFactor q ψ p) +
      loadOf q k j (gamma p) * structureFactor q ψ p +
      P.penalty/(2*t)^2 * squareMode q (liftCost t K ψ) ψ p := by
  have h := moment_test hl ht hg hn q p (P.y (gamma p)) (P.penalty/(2*t))
  rw [offset_eq hd,slope_eq hd] at h
  have hb := mul_le_mul_of_nonneg_right (hf.bound _ (gamma_lo p) (gamma_hi p))
    (structure_nonneg q ψ p)
  apply le_of_mul_le_mul_left _ hf.pos
  field_simp at h ⊢
  linarith only [h,mul_le_mul_of_nonneg_right hb (sq_nonneg t)]

theorem score (hf : Fits P q k j) (hl : Even (L+3)) (ht : 0 < t)
    (hk : 0 ≤ K) (hj : 0 < Instrument.weight q t K) (hg : Ground t K (2*K) L ψ)
    (hn : HasCount m ψ) (hi : ∀ i : Site L, Function.Injective (starAt i)) (hd : K = 2*t*d) :
    merit P q d (inBox L ψ) (avg L P.y) (avg L (fun x => P.y x*x)) ≤
      loadSum q k j L (structureFactor q ψ) := by
  have hv := result hl ht hk hg hn q hj
  have he := sum_le_sum (s:=univ) fun p _ => one hf hl ht hg hn hd p
  simp only [← mul_sum,sum_add_distrib,sum_sub_distrib,hv.origin,hv.first,second_moment hv,
    at_zero hl ht hg,normalized ht hg hn,rule hl ht hg hn hi hd] at he
  rw [merit,avg,avg,loadSum,bond]
  have hw := volume_pos L
  field_simp at he ⊢
  linarith only [he]

end XY.Square.Momentum.Spectrum
