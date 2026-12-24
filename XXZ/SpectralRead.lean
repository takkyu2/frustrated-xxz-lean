module

public import XXZ.Reading

/-!
# Exact finite spectral formula for the trial cost
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Dynamic


open Matrix
variable {X : Type} [Fintype X] {H : Op X} {φ : Wave X}

theorem stationary (hh : H.IsHermitian) (hz : H *ᵥ φ = 0) (A : Op X) :
    ev φ (adOp H A) = 0 := by
  have he (D : Op X) : ev φ (D*H) = 0 := by
    rw [← br_ev,← mulVec_mulVec,hz,Matrix.mulVec_zero,br_zero]
  have ht := ev_adjoint φ (Aᴴ*H)
  rw [conjTranspose_mul,hh.eq,conjTranspose_conjTranspose,he,map_zero] at ht
  rw [adOp,ev_sub,ht,he,sub_zero]

theorem shift_read {ψ : Wave X} (he : ∀ A, ev ψ (adOp H A) = 0)
    (n : ℕ) (A B : Op X) :
    ev ψ (adOp ((adOp H)^[n] A) B) = (-1:ℂ)^n * ev ψ (adOp A ((adOp H)^[n] B)) := by
  induction n generalizing B with
  | zero => simp
  | succ n ih =>
    have h (C : Op X) : adOp (adOp H C) B =
        adOp H (adOp C B) - adOp C (adOp H B) := by unfold adOp; noncomm_ring
    rw [Function.iterate_succ_apply',h,ev_sub,he,zero_sub,ih,Function.iterate_succ_apply,pow_succ]
    ring

theorem interleave {ψ : Wave X} (he : ∀ A, ev ψ (adOp H A) = 0)
    (J : Op X) (n m : ℕ) (hn : Odd n) :
    ev ψ (adOp ((adOp H)^[n] J) (adOp ((adOp H)^[m] J) H)) =
      ev ψ (adOp J ((adOp H)^[n+(m+1)] J)) := by
  rw [ad_swap ((adOp H)^[m] J),show ∀ A B : Op X, adOp A (-B) = -adOp A B by
    intros; unfold adOp; noncomm_ring,ev_neg,shift_read he,hn.neg_one_pow,
    neg_one_mul,neg_neg,Function.iterate_add_apply,Function.iterate_succ_apply']

def gain (s : Lines) (p : Coeff) := ∑ k ∈ p.support, p k * s.moment (2*k+1)
def drag (s : Lines) (p : Coeff) :=
  ∑ k ∈ p.support, ∑ j ∈ p.support, p k * p j * s.moment ((2*k+1)+(2*j+1+1))

variable {L : ℕ} {ψ : Wave (Site L)} {t K μ h E : ℝ}

theorem gain_read (hg : FieldGround t K μ h E L ψ) (hi : UniformWave ψ) (p : Coeff) :
    currentMean t ((driver t K μ h p).action (inBox L ψ)) =
      -4 * gain (hg.lines false) p := by
  rw [read_first hi (driver_skew _ _ _ _ _ _),driver_box]
  simp only [sum_ad,smul_ad,ev_sum,ev_smul,Complex.re_sum,Complex.re_ofReal_mul,Finset.sum_div,
    gain,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hg.moment_odd false (show Odd (2*k+1) from ⟨k,rfl⟩),ad_swap _ (current t L false),
    ev_neg,Complex.neg_re]
  ring

theorem drag_read (hg : FieldGround t K μ h E L ψ) (hi : UniformWave ψ) (p : Coeff) :
    let T := driver t K μ h p
    densityEnergy t K μ (T.action (T.action (inBox L ψ))) -
      2*h*(amplitude (T.action (T.action (inBox L ψ)))).re =
      8 * drag (hg.lines false) p := by
  dsimp only
  have he : ∀ A, ev ψ (adOp (fieldOp t K μ h L) A) = 0 := by
    rw [← ad_field t K μ h E L]
    exact stationary (gap_hermitian _ _ _ _ _ _) hg.zero
  rw [read_second hi (driver_skew _ _ _ _ _ _),driver_box]
  simp only [sum_ad,smul_ad,ad_sum,ad_smul,ev_sum,ev_smul,Complex.re_sum,Complex.re_ofReal_mul,
    Finset.sum_div,drag,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
  rw [interleave he _ _ _ (show Odd (2*k+1) from ⟨k,rfl⟩),
    hg.moment_odd false (show Odd ((2*k+1)+(2*j+1+1)) from ⟨k+j+1,by omega⟩)]
  ring

end XY.Square.Dynamic
