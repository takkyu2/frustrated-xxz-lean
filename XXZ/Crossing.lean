module

public import XXZ.Barrier

/-!
# Lower growth along the moving barrier for one period
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {M D Q : ℂ → Op X} {P a δ : ℝ}

def floorRate (a δ t : ℝ) := a + 3*δ - 4*δ*Real.exp t

def wall (M : ℂ → Op X) (a δ t : ℝ) := above (M t) (floorRate a δ t)

theorem wall_d (hm : Differentiable ℂ M) (a δ t : ℝ) :
    HasDerivAt (wall M a δ) (deriv (rate M) t -
      (-(4*δ*Real.exp t)) • (1:Op X)) t := by
  have h := (rate_smooth hm).1 t
  have h₁ : HasDerivAt (floorRate a δ) (-(4*δ*Real.exp t)) t :=
    ((Real.hasDerivAt_exp t).const_mul (4*δ)).const_sub _
  exact h.hasDerivAt.sub (h₁.smul_const _)

def Near (M : ℂ → Op X) (P a δ : ℝ) :=
  ∀ t ∈ Set.Icc 0 P, ‖deriv (rate M) t‖ ≤ δ ∧
    ∀ ψ, val ψ (drift (M t)) ≤ (a+δ)*mass ψ

theorem floor_initial (M : ℂ → Op X) (a δ : ℝ) (ψ : Wave X) :
    val ψ (wall M a δ 0) = val ψ (rate M 0) - (a-δ)*mass ψ := by
  simp only [Real.exp_zero,wall,above,floorRate,val_sub,val_scale,val_one,rate]
  ring

theorem cross_first {F : ℝ → ℝ → Op X} (h : First F (fun i : ℝ => M i))
    (h₀ : ∀ i, F i 0 = 1) (hm : Differentiable ℂ M)
    (hd : 0 < δ) (hn : Near M P a δ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i ∈ Set.Icc 0 P, ∀ ψ, 0 ≤ val ψ (wall M a δ (i + -(1/2)*t)) →
      0 ≤ val (F i t *ᵥ ψ) (wall M a δ (i + (1/2)*t)) ∧
      Real.exp ((a - 4*δ*Real.exp P)*t)^2 * mass ψ ≤ mass (F i t *ᵥ ψ) := by
  have hz : Differentiable ℝ (wall M a δ) := fun t => (wall_d hm a δ t).differentiableAt
  have hc : Continuous (deriv (wall M a δ)) := by
    rw [funext fun t => (wall_d hm a δ t).deriv]
    exact (rate_smooth hm).2.sub (by fun_prop)
  have hk : Continuous (fun i : ℝ => 2*floorRate a δ i + 1) := by unfold floorRate; fun_prop
  have hh := h.carry h₀ (isCompact_Icc (a := 0) (b := P)) hd hz hc continuous_id hk
  have hl := h.lower h₀ _ (First.shift hz hc continuous_id (-(1/2)))
    (isCompact_Icc (a := 0) (b := P)) (a-4*δ*Real.exp P) hd
  suffices H : (∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i ∈ Set.Icc 0 P, ∀ ψ, 0 ≤ val ψ (wall M a δ (i + -(1/2)*t)) →
      0 ≤ val (F i t *ᵥ ψ) (wall M a δ (i + (1/2)*t))) ∧
      (∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i ∈ Set.Icc 0 P, ∀ ψ, 0 ≤ val ψ (wall M a δ (i + -(1/2)*t)) →
      Real.exp ((a-4*δ*Real.exp P)*t)^2 * mass ψ ≤ mass (F i t *ᵥ ψ)) by
    filter_upwards [H.1,H.2] with t h₁ h₂ i hi ψ hψ
    exact ⟨h₁ _ hi _ hψ,h₂ _ hi _ hψ⟩
  constructor
  · apply hh
    intro i hi ψ
    simp only [id_eq,(wall_d hm a δ i).deriv]
    apply le_trans _ (barrier_val ψ (M i) (deriv (rate M) i) (floorRate a δ i)
      (-(4*δ*Real.exp i)))
    unfold floorRate
    linarith only [(hn i hi).2 ψ,mul_le_mul_of_nonneg_right (hn i hi).1 (mass_nonneg ψ)]
  apply hl
  intro i hi ψ
  simp only [id_eq,mul_zero,add_zero,wall,above,val_sub,val_scale,val_one,floorRate]
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr hi.2) hd.le) (mass_nonneg ψ)
  linarith only [he,mul_nonneg hd.le (mass_nonneg ψ)]

end XY.Square.Pulse
