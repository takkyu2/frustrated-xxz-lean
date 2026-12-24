module

public import XXZ.TorWeight

/-!
# Resolving the second commutator sum by Fourier orthogonality
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Momentum

open Finset Matrix Instrument Pulse.Axis

variable {L n j : ℕ} {t K r s a b A B C D J x y z : ℝ}
  {m : ℤ} {ψ : Wave (Site L)} {q : Bool} {p : Site L} {ω : State}

def second (P H : Op (Site L)) (ψ : Wave (Site L)) := mass (H *ᵥ P *ᵥ ψ)

def squareMode (q : Bool) (H : Op (Site L)) (ψ : Wave (Site L)) (p : Site L) :=
  (second (sample q (cosWave p)) H ψ + second (sample q (sinWave p)) H ψ)/volume L

theorem square_symm (q : Bool) (H : Op (Site L)) (ψ : Wave (Site L)) (p : Site L) :
    squareMode q H ψ p =
      (second (transform (axis q) p) H ψ + second (transform (axis q) (-p)) H ψ) / 2 := by
  let g := fun i => H * axis q i
  have hi : transform g p = H * transform (axis q) p := by
    simp only [g,transform,mul_sum,Matrix.mul_smul]
  have he : (transform g p)ᴴ * transform g p + (transform g (-p))ᴴ * transform g (-p) =
      ((2 / volume L : ℝ):ℂ) •
        ((H * sample q (cosWave p))ᴴ * (H * sample q (cosWave p)) +
         (H * sample q (sinWave p))ᴴ * (H * sample q (sinWave p))) := by
    simp only [transform,g,conjTranspose_sum,sum_mul,mul_sum,sample,Instrument.mode,
      ← sum_add_distrib,smul_sum,Matrix.mul_smul]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [conjTranspose_smul,Complex.star_def,Matrix.smul_mul,
      smul_smul,mul_comm (coeffP _ _),coeffP_mul,Complex.conj_ofReal,neg_tone,starRingEnd_self_apply,
      ← add_smul,cosWave,sinWave]
    congr 1
    rw [show (volume L:ℂ)⁻¹ = (((volume L)⁻¹ : ℝ):ℂ) by simp]
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> ring
  have ht := congrArg (fun A => (ev ψ A).re) he
  have hi' : transform g (-p) = H * transform (axis q) (-p) := by
    simp only [g,transform,mul_sum,Matrix.mul_smul]
  simp only [hi,hi',ev_add,ev_smul,Complex.add_re,Complex.re_ofReal_mul,ev_square,Complex.ofReal_re] at ht
  unfold squareMode second
  simp only [mulVec_mulVec]
  rw [ht]
  ring

theorem square_total (q : Bool) (H : Op (Site L)) (ψ : Wave (Site L)) :
    ∑ p, squareMode q H ψ p = ∑ i, second (axis q i) H ψ := by
  have he := transform_mass (fun i => H * axis q i) ψ (L:=L)
  have hi (p) : transform (fun i => H * axis q i) p = H * transform (axis q) p := by
    simp only [transform,mul_sum,Matrix.mul_smul]
  simp only [hi,← mulVec_mulVec] at he
  have hr := Equiv.sum_comp (Equiv.neg (Site L)) (fun p => second (transform (axis q) p) H ψ)
  simp only [Equiv.neg_apply] at hr
  simp only [square_symm,← sum_div,sum_add_distrib,hr,add_self_div_two]
  exact he

end XY.Square.Momentum
