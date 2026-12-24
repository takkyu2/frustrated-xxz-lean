module

public import XXZ.ExposedRule

/-!
# Common scalar density through the entire isotropic boundary
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Iso

variable {t K μ a b c v x C : ℝ} {ω η ξ : State}
  {V U : State → ℝ} {F : ℕ → State → ℝ}
  {A B : Spot} {d : Bool} {i j k : Cell}

open Selection Port

theorem rule_of (hr : Region t K μ) (hs : Score t K μ U)
    (he : ∀ ω, Minimizes t K μ ω → V ω = U ω - densityEnergy a (2*a) c ω + b)
    (hm : Midpoint t K μ V) : Rule t K μ V := by
  have hp : Parallel t K μ V := ⟨a,c,b,U,hs,he⟩
  refine ⟨hp.cont,hm,hp.support hr.pos hr.upper hr.lower,?_⟩
  intro v hv ω hw hn hmax
  have hu : Leads t K μ a (2*a) c v U ω := by
    intro η hη
    have hl := score_le hp.cont hη v
    rw [hmax,he _ hw.1,he _ hη] at hl
    linarith only [hl]
  exact hu.flat hr.pos (inside hr.pos hr.upper hr.lower a) hv hs.plays hw hn

theorem from_score (hr : Region t K μ) (hs : Score t K μ V)
    (hm : Midpoint t K μ V) : Rule t K μ V :=
  rule_of (a := 0) (c := 0) (b := 0) hr hs (fun _ _ => by simp [densityEnergy]) hm

theorem density_turn {z : ℂ} (hz : ‖z‖ = 1) (η : State) : rho (phase z η) = rho η :=
  congrArg Complex.re (phase_neutral hz _ [(0,true),(0,false)] (by decide))

theorem density_middle (hm : Mid ω η ξ) : rho ω = (rho η + rho ξ)/2 := by
  unfold rho
  rw [hm]
  simp

theorem scalar (hr : Region t K μ) (c : ℝ) (hη : Minimizes t K μ η)
    (hm : transverse η = M t K μ) (hw : Minimizes t K μ ω) :
    c * rho ω ≤ c * rho η := by
  have h : Rule t K μ (fun ω => c * rho ω) := by
    apply rule_of (b := 0) (a := 0) (c := c) hr (Score.zero _ _ _)
    · intro u _
      unfold densityEnergy
      ring
    intro u y z _ _ _ hu
    simp only [density_middle hu]
    ring
  have hc : Controlled η (fun ω => c * rho ω) :=
    ⟨0,fun z hz => by simp only [turnY,density_turn hz,density_turn (show ‖-Complex.I‖ = 1 by simp),
      zero_mul,add_zero,le_refl]⟩
  simpa only [turnY,density_turn (show ‖-Complex.I‖ = 1 by simp)] using h.compare hr hη hm hc hw

theorem fixed (ht : 0 < t) (hk : K ≤ 2*t) (hl : -2*t < K)
    (hw : Minimizes t K μ ω) : FixedDensity t K μ (rho ω) := by
  have hb : |K| ≤ 2*t := abs_le.mpr ⟨by linarith,hk⟩
  rcases (M_nonneg t K μ).eq_or_lt with he|hp
  · exact (Upper.agree_zero ht hb he.symm).fixed hw
  obtain ⟨η,hη,hm,_⟩ := M_attained t K μ
  have hr : Region t K μ := ⟨ht,hk,hl,hp⟩
  have hh (v) (hv : Minimizes t K μ v) : rho v = rho η := by
    linarith only [scalar hr 1 hη.1 hm hv,scalar hr (-1) hη.1 hm hv]
  exact fun _ h => (hh _ h).trans (hh _ hw).symm

theorem deriv (ht : 0 < t) (hk : K ≤ 2*t) (hl : -2*t < K)
    (hw : Minimizes t K μ ω) : HasDerivAt (pressure t K) (rho ω) μ :=
  (fixed ht hk hl hw).deriv

theorem continuous_density {p : Parameters}
    (v : Parameters → State) (hv : ∀ z, Minimizes z.1 z.2.1 z.2.2 (v z))
    (ht : 0 < p.1) (hk : p.2.1 ≤ 2*p.1) (hl : -2*p.1 < p.2.1) :
    ContinuousAt (fun z => rho (v z)) p := by
  apply tendsto_of_subseq_tendsto
  intro z hz
  obtain ⟨ω,u,_,hu,he⟩ := ti_subseq (m := v ∘ z) (fun i => (hv _).1)
  have h := min_limit (hz.comp hu.tendsto_atTop) he (fun _ => hv _)
  refine ⟨u,?_⟩
  dsimp only
  rw [← fixed ht hk hl (hv p) _ h]
  exact continuous_rho.continuousAt.tendsto.comp he

theorem smooth (ht : 0 < t) (hk : K ≤ 2*t) (hl : -2*t < K) :
    ContDiff ℝ 1 (pressure t K) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun u => (deriv ht hk hl (chosen_min t K u)).differentiableAt,
    continuous_iff_continuousAt.mpr fun μ => ?_⟩
  have he : _root_.deriv (pressure t K) = selected t K := by
    funext u
    exact (deriv ht hk hl (chosen_min t K u)).deriv
  rw [he]
  exact (fixed ht hk hl (chosen_min t K μ)).selected_limit


end Iso

end XY.Square.Pulse
