module

public import XXZ.PenaltyLine

/-!
# A genuine full-Fock-space ground vector for the fitted potential
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Selection

open Switch XY.Square.Dynamic Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {X : Type} [Fintype X] {L : ℕ} {m n : Table (Site L)} {ω η : State}
  {t K μ h E δ : ℝ} {S : Finset (Word Cell)} {ψ : Wave (Site L)}

theorem hom_eval {X : Type} [Fintype X] (v : Wave X) (A : Op X) :
    ∃ u, mass u = 1 ∧ (ev v A).re = mass v * (ev u A).re := by
  obtain ⟨u,hu,he⟩ := pure_normalize v
  refine ⟨u,hu,?_⟩
  rw [← moment_pure,he,← moment_pure]
  simp only [moment,Pi.smul_apply,Complex.real_smul,mul_left_comm (A _ _) (mass v : ℂ),
    ← mul_sum,Complex.re_ofReal_mul]

def changed (t K μ h : ℝ) (L : ℕ) (F : Config (Site L) → ℝ) :=
  fieldOp t K μ h L + Diag.op F

theorem op_self (F : Config X → ℝ) : (Diag.op F).IsHermitian := by
  ext σ τ
  by_cases he : σ = τ
  · subst τ
    simp [Diag.op]
  simp [Diag.op,he,Ne.symm he]

theorem changed_self (t K μ h : ℝ) (L : ℕ) (F : Config (Site L) → ℝ) :
    (changed t K μ h L F).IsHermitian :=
  (field_hermitian _ _ _ _ _).add (op_self _)

theorem changed_value (hψ : mass ψ = 1) (t K μ h δ : ℝ) (S : Finset (Word Cell))
    (ω η : State) (r : ℝ) :
    (ev ψ (changed t K μ h L (fun σ => cost δ S ω η L σ - r))).re =
      volume L * linear t K μ h δ S ω η (image (pureMoments ψ)) - r := by
  have hm := pure_ensemble hψ
  have hr := ensemble_family hm
  rw [changed,ev_add,Complex.add_re,← moment_pure ψ (Diag.op _),← Diag.mean_op hr,
    Diag.mean_sub,Diag.mean_const hm,cost_mean hr,linear,bare_pure,mul_add,
    mul_div_cancel₀ _ (volume_pos _).ne']
  ring

theorem FitsBox.ground (hm : FitsBox t K μ h δ S ω (pureMoments ψ)) (hψ : mass ψ = 1) :
    ∃ r : ℝ, let F := fun σ => cost δ S ω (image (pureMoments ψ)) L σ - r
             (changed t K μ h L F).PosSemidef ∧ changed t K μ h L F *ᵥ ψ = 0 := by
  let v := image (pureMoments ψ)
  let r := volume L * linear t K μ h δ S ω v v
  let F := fun σ => cost δ S ω v L σ - r
  have hp : (changed t K μ h L F).PosSemidef := by
    apply ev_real_le_posSemidef (changed_self ..)
    intro u
    obtain ⟨z,hz,he⟩ := hom_eval u (changed t K μ h L F)
    rw [he]
    refine mul_nonneg (mass_nonneg _) ?_
    unfold F
    rw [changed_value hz]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      (hm.line (pure_ensemble hz)) (volume_pos L).le)
  refine ⟨r,hp,(quadratic_kernel hp).mp ?_⟩
  rw [changed_value hψ,sub_self]

end XY.Square.Selection
