module

public import XXZ.TrackEnergy

/-!
# Exact range of the limiting translation averages
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator


open XY.Square.Dynamic Switch Expansion

variable {t K μ a b c : ℝ} {v : Trial Run} {w : Observer} {ω : State}

theorem Arises.state (h : Arises (base t K μ) w) :
    ∃ ω, Minimizes t K μ ω ∧ Tracks w ω := by
  obtain ⟨v,hn,hw,he⟩ := h
  obtain ⟨ω,ho,hh⟩ := take_sample v hn
  have hL : Tendsto v.L stages atTop := hn.symm ▸ stage_snd
  have hp := ((continuous_densityEnergy t K μ).continuousAt.tendsto.comp hh).add
    ((box_pressure_limit t K μ).comp hL)
  have hz := tendsto_nhds_unique_of_eventuallyEq he hp
    (Eventually.of_forall fun i => loss_base v i t K μ)
  obtain ⟨ξ,hξ⟩ := ti_exists t K μ
  refine ⟨ω,⟨ho,fun η hη => ?_⟩,tracks_of hw hh⟩
  linarith only [hz,hξ.pressure,hξ.2 η hη]

theorem rapid_state (h : Minimizes t K μ ω) :
    ∃ w, Rapid (base t K μ) w ∧ Tracks w ω := by
  let u : Trial Run := ⟨Prod.snd,fun i => sampleBox ω i.2,fun i => sampleBox_mem h.1.1 i.2⟩
  obtain ⟨w,hw⟩ := observe u stages
  have hs (i : Run) : u.sample i = approx ω i.2 := by
    rw [Trial.sample,meanRead_eq (u.unit i),central_id (uniform ω i.2)]
    rfl
  refine ⟨w,⟨u,rfl,hw,?_⟩,tracks_of hw (((approx_limit h.1).comp stage_snd).congr
    fun i => (hs i).symm)⟩
  have hp : Tendsto (fun i : Run => excess t K μ ω i.2 / i.1^2) nested (𝓝 0) := by
    rw [tendsto_iff_forall_eventually_mem]
    intro U hU
    rw [nested,eventually_curry_iff]
    refine Eventually.of_forall fun s => ?_
    have hh : Tendsto (fun L => excess t K μ ω L / s^2) atTop (𝓝 0) := by
      simpa using (excess_zero h).div_const (s^2)
    exact hh.eventually (eventually_mem_set.mpr hU)
  apply (hp.mono_left stages_le).congr
  intro i
  rw [loss_base,hs]
  rfl

theorem passive_state (h : Minimizes t K μ ω) :
    ∃ w, Passive (base t K μ) w ∧ Tracks w ω := by
  obtain ⟨w,hw,hs⟩ := rapid_state h
  exact ⟨w,hw.arises.passive (base_local _ _ _) (base_self _ _ _),hs⟩

def MatchesScore (t K μ a b c : ℝ) (V : State → ℝ) (f : ℝ → ℝ) :=
  ∀ x : ℝ, (∀ ω, Minimizes t K μ ω →
      x*ordinate ω - densityEnergy a b c ω + V ω ≤ f x) ∧
    ∃ ω, Minimizes t K μ ω ∧ f x = x*ordinate ω - densityEnergy a b c ω + V ω

def Plays (t K μ : ℝ) (V : State → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∃ (ι : Type) (_ : Fintype ι) (N : ι → Note),
    (∀ i, (N i).Works) ∧
    ∀ w, Arises (base t K μ) w → ∀ ω, Minimizes t K μ ω → Tracks w ω →
      |tune (base t K μ) N w - V ω| ≤ ε

theorem plays_test {f : ℝ → ℝ} {V : State → ℝ}
    (hs : Stays t K a b) (hf : Continuous f) (hm : MatchesScore t K μ a b c V f)
    (h : Plays t K μ V) : Ray.Envelope f := by
  apply test (carrier hs μ c) hf
  intro M ε _ he
  obtain ⟨ι,hi,N,hN,hv⟩ := h (ε/2) (half_pos he)
  refine ⟨ι,hi,N,hN,?_,?_⟩
  · intro x _ w hw
    obtain ⟨ω,ho,ht⟩ := hw.state
    rw [ht.target ho.1]
    linarith only [he,(hm x).1 ω ho,(abs_le.mp (hv w hw ω ho ht)).2]
  intro x _
  obtain ⟨ω,ho,hh⟩ := (hm x).2
  obtain ⟨w,hw,ht⟩ := rapid_state ho
  refine ⟨w,hw,?_⟩
  rw [ht.target ho.1]
  linarith only [he,hh,(abs_le.mp (hv w hw.arises ω ho ht)).1]

end XY.Square.Pulse
