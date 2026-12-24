module

public import XXZ.TorHessian

/-!
# Optimizing the two real phases and computing the inverse transform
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

def structureFactor (q : Bool) (ψ : Wave (Site L)) (p : Site L) :=
  (value q ψ (cosWave p) + value q ψ (sinWave p)) / volume L

theorem structure_nonneg (q : Bool) (ψ : Wave (Site L)) (p : Site L) :
    0 ≤ structureFactor q ψ p :=
  div_nonneg (add_nonneg (mass_nonneg _) (mass_nonneg _)) (volume_pos _).le

theorem cost (hl : Even (L+3)) (ht : 0 ≤ t) (hk : 0 ≤ K)
    (hg : Ground t K (2*K) L ψ) (q : Bool) (p : Site L) :
    4 * strength q t K (lap p) * volume L * (structureFactor q ψ p)^2 ≤
      first q t K ψ (cosWave p) + first q t K ψ (sinWave p) := by
  let s := structureFactor q ψ p
  have hs : s * volume L = value q ψ (cosWave p) + value q ψ (sinWave p) :=
    div_mul_cancel₀ _ (volume_pos L).ne'
  have hh := add_le_add (hessian hl ht hk hg (cos_eig p) (lap_pos p) q (2*s))
    (hessian hl ht hk hg (sin_eig p) (lap_pos p) q (2*s))
  rw [← mul_add,wave_sum,sub_add_sub_comm,← mul_add,← hs] at hh
  change _ * s^2 ≤ _
  linarith only [hh]

theorem transform_pair_real (q : Bool) (p : Site L) :
    (transform (axis q) p)ᴴ * transform (axis q) p +
      (transform (axis q) (-p))ᴴ * transform (axis q) (-p) =
    ((2 / volume L : ℝ):ℂ) •
      ((sample q (cosWave p))ᴴ * sample q (cosWave p) +
        (sample q (sinWave p))ᴴ * sample q (sinWave p)) := by
  simp only [transform,conjTranspose_sum,sum_mul,mul_sum,sample,Instrument.mode,
    ← sum_add_distrib,smul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [conjTranspose_smul,Complex.star_def,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,mul_comm (coeffP _ _),coeffP_mul,Complex.conj_ofReal,neg_tone,starRingEnd_self_apply,← add_smul,
    cosWave,sinWave]
  congr 1
  rw [show (volume L:ℂ)⁻¹ = (((volume L)⁻¹ : ℝ):ℂ) by simp]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring

end Momentum

end XY.Square
