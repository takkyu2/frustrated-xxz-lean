module

public import XXZ.TrialRay

/-!
# Analytic rigidity forces all stationary gradients to vanish
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator


open Expansion

variable {t K μ a b c : ℝ} {w : Observer} {ω : State} {A B : Spot} {G : BulkOp}

open Polynomial Spectral

variable {p q : P} {r R ε : ℝ}

variable {d : Bool}

variable {C : Spot}

variable {η ξ : State} {x y : Cell}

open Selection

theorem Control.sandwich (h : Control t K μ c) (ht : 0 < t) (hk : |K| < 2*t)
    (hc : 0 ≤ c) (x : Cell) :
    ∃ g : ℝ → ℝ, Ray.Envelope g ∧
      (∀ s, 2*c ≤ s → g s ≤ s*M t K μ) ∧
      ∀ η, AlignedState t K μ η → ∀ s, s*transverse η + standing t K μ x η ≤ g s := by
  let u := Ultrafilter.of (atTop (α := ℕ))
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hv (s : ℝ) : ∃ y, Tendsto (fun n => trialRay t K μ x n s) u (𝓝 y) := by
    let f := fun n => trialRay t K μ x n s
    have hh : ∀ᶠ n in (u : Filter ℕ), f n ∈ Set.Icc (-(|s| * 2+8)) (|s| * 2+8) :=
      Eventually.of_forall fun n => abs_le.mp (ray_bound t K μ x n s)
    obtain ⟨y,_,hy⟩ := isCompact_Icc.ultrafilter_le_nhds' (u.map f) hh
    exact ⟨y,hy⟩
  choose g hg using hv
  refine ⟨g,?_,?_,?_⟩
  · apply Ray.Envelope.limit (a := trialRay t K μ x) (l := (u : Filter ℕ))
      (fun _ => tilt_envelope ht hk μ x _) (fun s _ => hg s)
    intro R _
    refine ⟨R*2+8,Eventually.of_forall fun n s hs hr => ?_⟩
    have hb := (abs_le.mp (ray_bound t K μ x n s)).2
    rw [abs_of_pos hs] at hb
    linarith only [hb,hr]
  · intro s hs
    exact le_of_forall_pos_le_add fun ε he =>
      le_of_tendsto (hg s) ((h.upper ht hc x hs he).filter_mono hu)
  intro η hη s
  apply le_of_tendsto_of_tendsto (((turn_value hη ht x).const_add
    (s*transverse η)).mono_left hu) (hg s)
  refine Eventually.of_forall fun n => ?_
  have hh := score_le (tilt_cont t K μ x n) (turn_min hη.minimum) s
  rwa [turn_ord hη.minimum] at hh

theorem Control.vanish (h : Control t K μ c) (ht : 0 < t) (hk : |K| < 2*t)
    (hc : 0 ≤ c) (x : Cell) (hη : AlignedState t K μ η) :
    standing t K μ x η = 0 := by
  obtain ⟨g,hg,hu,hl⟩ := h.sandwich ht hk hc x
  obtain ⟨v,hv,he⟩ := aligned_max ht K μ
  have hh : ∀ᶠ s in atTop, g s = s*M t K μ + 0 := by
    filter_upwards [eventually_ge_atTop (2*c)] with s hs
    rw [add_zero]
    have hi := hl v hv s
    rw [he] at hi
    exact le_antisymm (hu s hs) ((le_add_of_nonneg_right (standing_nn hv.minimum x)).trans hi)
  have hb (s : ℝ) (hs : 0 < s) : standing t K μ x η ≤ s*(M t K μ - transverse η) := by
    have ha := hl η hη s
    rw [hg.rigid hh s hs] at ha
    linarith
  refine le_antisymm ?_ (standing_nn hη.minimum x)
  have he' := (show Tendsto (fun s : ℝ => s) (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).mul_const
    (M t K μ - transverse η)
  rw [zero_mul] at he'
  exact ge_of_tendsto he' (by filter_upwards [self_mem_nhdsWithin] with s hs using hb s hs)


end XY.Square.Pulse
