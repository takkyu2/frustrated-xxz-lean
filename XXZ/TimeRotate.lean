module

public import XXZ.TimeCluster

/-!
# Two-sided spin rotations acting on arbitrary complex word functionals
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Time

open Expansion Finset Set Matrix
open scoped Matrix.Norms.L2Operator

variable {t K μ h E r s y a b D : ℝ} {ω η : State} {u v w : Word Cell}
  {c d : Weights} {F G : ℝ → State} {P Q : TableFlow}

open Neel
variable {L : ℕ} {X : Type} [Fintype X] {g : X → ℂ} {z : ℂ}
  {R S : State → State} {U V : Op (Site L)}

def phases (g : X → ℂ) : Op X := diagonal (wavePhase g)

theorem phase_gate (hg : ∀ i, ‖g i‖ = 1) : IsGate (phases g) := by
  apply Matrix.ext
  intro i j
  by_cases he : i = j
  · subst j
    simp [phases,Matrix.mul_diagonal,Complex.conj_mul',wavePhase_norm _ hg]
  simp [phases,Matrix.mul_diagonal,he]

theorem phase_right (hg : ∀ i, ‖g i‖ = 1) (w : Word X) :
    act (phases g) (wordOp w) = wordPhase g w • wordOp w := by
  have he (ψ : Wave X) : phases g *ᵥ ψ = phased g ψ := by
    funext i
    rw [phases,mulVec_diagonal]; rfl
  have hf : wordOp w * phases g = wordPhase g w • (phases g * wordOp w) := by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [← mulVec_mulVec,smul_mulVec,← mulVec_mulVec,he,he]
    exact funext (phase_action g hg _ w)
  rw [act,mul_assoc,hf,Matrix.mul_smul,← mul_assoc,
    show (phases g)ᴴ * phases g = 1 from phase_gate hg,one_mul]

def Executes (R : State → State) (U : Op (Site L)) : Prop :=
  ∀ (m : Expansion.Dual L) w, R (readAt 0 m) w = m (act U (atSite 0 w))

theorem Executes.comp (hr : Executes R U) (hs : Executes S V) : Executes (R ∘ S) (U*V) := by
  intro m w
  let n : Expansion.Dual L :=
    { toFun := fun Z => m (act V Z)
      map_add' := fun Z W => by rw [act_add,map_add]
      map_smul' := fun c Z => by rw [act_smul,map_smul]; rfl }
  rw [Function.comp_apply,show S (readAt 0 m) = readAt 0 n from funext (hs m),hr,act_comp]
  rfl

theorem rotate_exec (q : Cell → ℂ) (f : Site L → ℂ) (hf : ∀ i, ‖f i‖ = 1)
    (he : f ∘ project L = q) : Executes (rotate q) (phases f) := by
  intro m w
  rw [rotate,readAt,at_zero,phase_right hf,map_smul,phase_relabel,he]
  rfl

theorem spin_aux {U : Op X} (h : Rotation a b U) (m : Op X →ₗ[ℂ] ℂ) (A : Op X) (w : Word X) :
    spin a b (fun v => m (A * wordOp v)) w = m (A * act U (wordOp w)) := by
  induction w generalizing A with
  | nil => simp [spin,h.gate.one]
  | cons z w ih =>
    obtain ⟨x,c⟩ := z
    have he (p : Word X) : prependWord p (fun v => m (A * wordOp v)) =
        fun v => m (A * wordOp p * wordOp v) := by
      funext v
      rw [prependWord,wordOp_append,mul_assoc]
    rw [spin,he,he,he,ih,ih,ih,ih,wordOp_cons x c w,h.gate.act_mul,h.letter,changed]
    simp only [wordOp_cons,wordOp_nil,mul_one,hop,two_smul,mul_add,mul_sub,add_mul,sub_mul,
      Matrix.mul_smul,Matrix.smul_mul,one_mul,map_add,map_sub,map_smul,smul_eq_mul,mul_assoc]
    ring

theorem spin_exec (h : Rotation a b U) : Executes (spin a b) U := by
  intro m w
  unfold readAt
  simpa only [one_mul,spin_relabel,at_zero] using
    spin_aux h m 1 (relabel (project L) w)

end Time

end XY.Square
