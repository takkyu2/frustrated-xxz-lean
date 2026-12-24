module

public import XXZ.TimeCompact
public import XXZ.LagTest

/-!
# Monotonic control of connected correlations after an imaginary-time delay
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Time

open Expansion Finset Set Matrix
open scoped Matrix.Norms.L2Operator

variable {t K μ h E r s y z R D : ℝ} {ω η : State} {u v w : Word Cell}
  {c d : Weights} {F G : ℝ → State} {P Q : TableFlow}

open Upper.Generating Selection Pulse.Iso
variable {q : Box t K μ} {a : Series t K μ η} {L : ℕ}

variable {X : Type} [Fintype X] {ψ : Wave X} {A B S T : Op X}

open Real

theorem bound (u v : Wave X) : ‖br u v‖ ≤ √(mass u) * √(mass v) := by
  refine (norm_sum_le ..).trans ?_
  simp only [norm_mul,Complex.norm_conj]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

theorem centered (hn : mass ψ = 1) (ht : Upper.Flow ψ T) (B : Op X) :
    mass (T *ᵥ (B *ᵥ ψ) - ev ψ B • ψ) = -(Upper.cov ψ (T*T) Bᴴ B).re := by
  let u := T *ᵥ (B *ᵥ ψ)
  have hm : br ψ u = ev ψ B := by
    rw [show u = (T*B) *ᵥ ψ by rw [← mulVec_mulVec],br_ev,ht.left]
  have hs : br u u = ev ψ (Bᴴ*(T*T)*B) := by
    unfold u
    rw [br_adj,ht.symm.eq,mulVec_mulVec,br_adj,mulVec_mulVec,mulVec_mulVec,br_ev,mul_assoc]
  have he : (mass (u - ev ψ B • ψ):ℂ) = -Upper.cov ψ (T*T) Bᴴ B := by
    rw [← br_self,sub_br,br_sub,br_sub,smul_br,smul_br,br_smul,br_smul,
      br_self ψ,hn,Complex.ofReal_one,hs,hm,br_flip u ψ,hm,Upper.cov,ev_adjoint]
    ring
  simpa only [Complex.ofReal_re,Complex.neg_re] using congrArg Complex.re he

theorem shrink (hn : mass ψ = 1) (hs : Upper.Flow ψ S) (ht : Upper.Flow ψ T)
    (ha : ‖A‖ ≤ 1) (B : Op X) :
    ‖Upper.cov ψ (S*T) A B‖ ≤ √(-(Upper.cov ψ (T*T) Bᴴ B).re) := by
  let v := T *ᵥ (B *ᵥ ψ) - ev ψ B • ψ
  have hv : br (Aᴴ *ᵥ ψ) (S *ᵥ v) = -Upper.cov ψ (S*T) A B := by
    unfold v
    rw [br_adj,conjTranspose_conjTranspose,mulVec_sub,mulVec_smul,hs.fixes,
      mulVec_sub,mulVec_smul,br_sub,br_smul,br_ev,mulVec_mulVec,mulVec_mulVec,mulVec_mulVec,
      br_ev,Upper.cov]
    simp only [mul_assoc]; ring
  have hh := Pulse.mass_bound ψ Aᴴ
  rw [hn,mul_one,l2_opNorm_conjTranspose] at hh
  have hu := hh.trans (pow_le_one₀ (norm_nonneg _) ha)
  have hl : mass (S *ᵥ v) ≤ mass v := by simpa using hs.small v
  rw [← centered hn ht,← norm_neg,← hv]
  exact (bound _ _).trans ((mul_le_mul (sqrt_le_sqrt hu) (sqrt_le_sqrt hl)
    (sqrt_nonneg _) (sqrt_nonneg _)).trans_eq (by rw [sqrt_one,one_mul]))

end Time

end XY.Square
