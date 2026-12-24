module

public import XXZ.HeatConvex
public import XXZ.Compression

/-!
# Bulk tangents at fixed temperature and the half-filling estimate
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Heat

open Matrix Finset
open scoped Matrix.Norms.L2Operator

variable {t K μ β r h : ℝ} {L M N : ℕ}
  {X Y I : Type} [Fintype X] [Fintype Y] {A B H : Op X}

variable {ρ : ℝ}

theorem tangent_of_limit {n : ℕ → ℕ} (hβ : 0 < β)
    (hn : Tendsto n atTop atTop)
    (hr : Tendsto (fun i => rho (gibbs t K μ β (n i))) atTop (𝓝 ρ)) :
    HeatTangent t K μ β ρ := fun ν =>
  le_of_tendsto_of_tendsto (((heat_limit t K μ hβ).comp hn).add (hr.const_mul (ν-μ)))
    ((heat_limit t K ν hβ).comp hn) (Eventually.of_forall fun i => finite_support _ _ _ _ hβ (n i))

theorem tangent (t K μ : ℝ) (hβ : 0 < β) :
    ∃ ω : State, TI ω ∧ Symmetric ω ∧ HeatTangent t K μ β (rho ω) ∧
      ∃ n : ℕ → ℕ, StrictMono n ∧ Tendsto (gibbs t K μ β ∘ n) atTop (𝓝 ω) := by
  obtain ⟨ω,_,n,hn,hw⟩ := bounded_compact.tendsto_subseq (gibbs_bounded t K μ β)
  refine ⟨ω,⟨limit_local hw ?_,limit_invariant hw (Eventually.of_forall fun _ =>
    gibbs_invariant _ _ _ _ _)⟩,?_,tangent_of_limit hβ hn.tendsto_atTop
      (continuous_rho.continuousAt.tendsto.comp hw),n,hn,hw⟩
  · intro X _ f
    exact (hn.tendsto_atTop.eventually (project_eventually_injective f)).mono fun i hi =>
      gibbs_restrict f hi
  intro w h
  exact tendsto_nhds_unique_of_eventuallyEq (tendsto_pi_nhds.mp hw w)
    tendsto_const_nhds (Eventually.of_forall fun i => gibbs_symmetric _ _ _ _ _ w h)

theorem heat_half (t K : ℝ) (hβ : 0 < β) : HeatTangent t K (2*K) β (1/2) :=
  tangent_of_limit hβ tendsto_id (by simpa only [gibbs_half] using
    (tendsto_const_nhds (x := (1:ℝ)/2) (f := atTop (α := ℕ))))

theorem convex (t K : ℝ) (hβ : 0 < β) :
    ConvexOn ℝ Set.univ (fun μ => heatPressure t K μ β) := by
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb he
  simp only [smul_eq_mul]
  obtain ⟨ω,_,_,ht,_⟩ := tangent t K (a*x+b*y) hβ
  have hx := mul_le_mul_of_nonneg_left (ht x) ha
  have hy := mul_le_mul_of_nonneg_left (ht y) hb
  linear_combination hx + hy - (heatPressure t K (a*x+b*y) β - (a*x+b*y)*rho ω) * he

theorem half_control (ht : 0 ≤ t) (hk : 0 < K) (hβ : 0 < β)
    (hr : HeatTangent t K (2*K) β ρ) : 4*K*(ρ-1/2)^2 ≤ 1/β := by
  let s := 8*K*(ρ-1/2)
  have hp := (hr (2*K+s)).trans (cold_limit t K _ hβ).2
  rw [add_sub_cancel_left] at hp
  have he : s*ρ ≤ s/2 + s^2/(16*K) + 1/β := by
    linarith only [hp,(cold_limit t K (2*K) hβ).1,Mirror.cap ht hk s]
  dsimp [s] at he
  field_simp at he ⊢
  linarith

end Heat

end XY.Square
