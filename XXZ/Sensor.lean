module

public import XXZ.Plays

/-!
# Local response as a continuous observable of every minimizing state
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

variable {p q : P} {r M R ε : ℝ}

def sensor (t K μ : ℝ) (ω : State) : Observer :=
  if h : Minimizes t K μ ω then (passive_state h).choose else 0

theorem sensor_spec (h : Minimizes t K μ ω) :
    Passive (base t K μ) (sensor t K μ ω) ∧ Tracks (sensor t K μ ω) ω := by
  rw [sensor,dite_eq_left h]
  exact (passive_state h).choose_spec

def measureAt (t K μ : ℝ) (ω : State) : Spot →ₗ[ℝ] ℝ := localMean (sensor t K μ ω)

theorem sensor_agree (ha : PatchOp A) (h : Minimizes t K μ ω) (ht : Tracks w ω) :
    localMean w A = measureAt t K μ ω A := by
  obtain ⟨_,_,he⟩ := ha.read
  exact (he w ω ht).trans (he _ ω (sensor_spec h).2).symm

theorem measure_cont (ha : PatchOp A) (t K μ : ℝ) :
    ContinuousOn (fun ω => measureAt t K μ ω A) {ω | Minimizes t K μ ω} := by
  obtain ⟨f,hf,he⟩ := ha.read
  exact hf.continuousOn.congr (fun ω h => he _ _ (sensor_spec h).2)

def spectrum (t K μ : ℝ) (A : Spot) (ω : State) :=
  patchLines (base t K μ) (sensor t K μ ω) A

theorem lines_agree (ha : PatchOp A) (h : Minimizes t K μ ω) (ht : Tracks w ω) :
    patchLines (base t K μ) w A = spectrum t K μ A ω := by
  refine LinearMap.ext fun p => ?_
  rw [spectrum,patchLines_eq,patchLines_eq,sensor_agree (ha.reader _ _ _ _) h ht]
  rfl

theorem spectrum_class (ha : PatchOp A) (t K μ : ℝ) :
    ∃ M R : ℝ, 0 ≤ M ∧ 0 < R ∧ ∀ ω, Minimizes t K μ ω →
      Admissible M R (spectrum t K μ A ω) := by
  obtain ⟨M,R,hm,hr,hc⟩ := patch_common ha t K μ
  exact ⟨M,R,hm,hr,fun _ h => hc _ (sensor_spec h).1⟩

theorem spectrum_cont (ha : PatchOp A) (t K μ : ℝ) (p : P) :
    ContinuousOn (fun ω => spectrum t K μ A ω p) {ω | Minimizes t K μ ω} :=
  (measure_cont (ha.reader t K μ p) t K μ).div_const _

def reply (t K μ : ℝ) (A : Spot) (v : ℝ) (ω : State) :=
  response (spectrum t K μ A ω) (v^2)

theorem approx_cont {α : Type} [TopologicalSpace α] {S : Set α} {f : α → ℝ}
    (he : ∀ ε : ℝ, 0 < ε → ∃ g, ContinuousOn g S ∧ ∀ x ∈ S, |g x - f x| ≤ ε) :
    ContinuousOn f S := by
  intro x hx
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨g,hg,hh⟩ := he (ε/4) (by positivity)
  filter_upwards [self_mem_nhdsWithin,Metric.tendsto_nhds.mp (hg x hx) (ε/4) (by positivity)]
    with y hy hd
  rw [Real.dist_eq] at hd ⊢
  rw [abs_lt] at hd ⊢
  have hx' := abs_le.mp (hh x hx)
  have hy' := abs_le.mp (hh y hy)
  constructor <;> linarith

theorem reply_cont (ha : PatchOp A) (t K μ : ℝ) (hv : 0 < r) :
    ContinuousOn (reply t K μ A r) {ω | Minimizes t K μ ω} := by
  obtain ⟨M,R,hm,hr,hc⟩ := spectrum_class ha t K μ
  apply approx_cont
  intro ε he
  obtain ⟨p,hp⟩ := accurate hm hr (pow_pos hv 2) (show 0 < ε*r^2 by positivity)
  refine ⟨fun ω => Spectral.value (spectrum t K μ A ω) (r^2) p,?_,?_⟩
  · simp only [value_remainder]
    exact spectrum_cont ha _ _ _ _
  intro ω hw
  exact (hp.sandwich (pow_pos hv 2) (hc ω hw)).1.trans_eq
    (mul_div_cancel_right₀ _ (pow_ne_zero _ hv.ne'))

end XY.Square.Pulse
