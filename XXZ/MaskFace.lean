module

public import XXZ.MaskLamp

/-!
# Every spatial density probe of mean zero vanishes on the exposed face
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

open Ray

namespace Port

open Disk Upper Expansion

variable {t K μ a b c v : ℝ} {w w' : Observer} {ω η : State} {f : Mask}
  {V : State → ℝ} {z : ℂ} {L : ℕ}

open Switch XY.Square.Dynamic

def Balanced (f : Mask) := ∀ L, ∑ i, f L i = 0

theorem mean_potential {m : Table (Site L)} (h : m ∈ ensembles (Site L)) (f : Mask) :
    mean m (Potential f L) = ∑ i, f L i * XY.pair m i i := by
  rw [mean,potential_eq,moment_sum,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [moment_smul,Complex.re_ofReal_mul]
  have hr := (show Rep m from ensemble_family h).word [(i,true),(i,false)]
  simpa [XY.pair,hop] using congrArg (fun z => f L i * z.re) hr

theorem Balanced.sample (h : Balanced f) (hω : Local ω) (L : ℕ) :
    mean (sampleBox ω L) (Potential f L) = 0 := by
  have he (x) : XY.pair (sampleBox ω L) x x = XY.pair (sampleBox ω L) 0 0 := by
    simpa using (uniform ω L).pair x 0
  simp only [mean_potential (sampleBox_mem hω _),he,← sum_mul,h L,zero_mul]

def onTori (m : (L : ℕ) → Table (Site L)) (hm : ∀ L, m L ∈ ensembles (Site L)) :
    Trial Run := ⟨Prod.snd,fun i => m i.2,fun i => hm i.2⟩

def average (m : (L : ℕ) → Table (Site L)) (L : ℕ) : State := meanRead (traceMean (m L))

theorem rapid_limit (h : Minimizes t K μ ω) {m : (L : ℕ) → Table (Site L)}
    (hm : ∀ L, m L ∈ ensembles (Site L))
    (hs : Tendsto (average m) atTop (𝓝 ω)) :
    ∃ w, RealizesAt t K μ w ω ∧ Watches (onTori m hm) stages w := by
  let u := onTori m hm
  obtain ⟨w,hw⟩ := observe u stages
  refine ⟨w,⟨⟨u,rfl,hw,?_⟩,tracks_of hw (hs.comp stage_snd),h⟩,hw⟩
  let a := fun L => densityEnergy t K μ (average m L) + boxPressure t K μ L
  have he : Tendsto a atTop (𝓝 0) := by
    simpa [a,h.pressure] using ((continuous_densityEnergy t K μ).continuousAt.tendsto.comp
      hs).add (box_pressure_limit t K μ)
  have hp : Tendsto (fun i : Run => a i.2 / i.1^2) nested (𝓝 0) := by
    rw [tendsto_iff_forall_eventually_mem]
    intro U hU
    rw [nested,eventually_curry_iff]
    refine Eventually.of_forall fun s => ?_
    have hh : Tendsto (fun L => a L / s^2) atTop (𝓝 0) := by
      simpa using he.div_const (s^2)
    exact hh.eventually (eventually_mem_set.mpr hU)
  apply (hp.mono_left stages_le).congr
  intro i
  rw [loss_base]
  rfl

theorem Balanced.zero (h : Balanced f) (hs : Small f v) (hv : 0 ≤ v)
    (hω : Minimizes t K μ ω) :
    ∃ w, RealizesAt t K μ w ω ∧ w (Potential f) = 0 := by
  have hk : average (sampleBox ω) = approx ω := by
    funext L
    rw [average,meanRead_eq (sampleBox_mem hω.1.1 _),central_id (uniform ω L)]
    rfl
  obtain ⟨w,hw,he⟩ := rapid_limit hω (sampleBox_mem hω.1.1) (by rw [hk]; exact approx_limit hω.1)
  refine ⟨w,hw,tendsto_nhds_unique_of_eventuallyEq (he _ (hs.loc hv)) tendsto_const_nhds ?_⟩
  exact Eventually.of_forall fun i => by
    change mean (sampleBox ω i.2) (Potential f i.2) / volume i.2 = 0
    rw [h.sample hω.1.1,zero_div]

def Leads (t K μ a b c v : ℝ) (V : State → ℝ) (ω : State) :=
  ∀ η, Minimizes t K μ η → v*ordinate η - densityEnergy a b c η + V η ≤
    v*ordinate ω - densityEnergy a b c ω + V ω

theorem Leads.zero (h : Leads t K μ a b c v V ω)
    (hs : Stays t K a b) (hv : 0 ≤ v) (hp : Plays t K μ V)
    (hf : Small f v) (hb : Balanced f) (hw : RealizesAt t K μ w ω) :
    w (Potential f) = 0 := by
  have ha := hf.carrier hv hs μ c
  have hu : Supports (base t K μ) (source a b c v f) (aimed a b c v f) :=
    ⟨ha.localG,ha.self,ha.regular,ha.varies,ha.target,fun h k => ha.runs h k⟩
  obtain ⟨w',hw',hz⟩ := hb.zero hf hv hw.2.2
  obtain ⟨d,D,hd⟩ := hf.loc hv
  apply hu.face (c := v*ordinate ω - densityEnergy a b c ω + V ω)
    (D := D) (fun w hw => (hw.passive ha.localG ha.self).bound _ d D hd) hp
  · intro η hη w ht _
    rw [ht.target hη.1]
    exact h η hη
  intro r hr
  rcases hr with (rfl|hr)
  · exact ⟨w,ω,hw,by rw [hw.2.1.target hw.2.2.1],rfl⟩
  exact ⟨w',ω,hw',by rw [hw'.2.1.target hw'.2.2.1],hz.trans (Set.mem_singleton_iff.mp hr).symm⟩

end Port

end XY.Square.Pulse
