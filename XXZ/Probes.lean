module

public import XXZ.CurrentBounds
public import XXZ.States
public import XY.OpticalResponse

/-!
# Neutral moments determine the imaginary-frequency response with or without a selecting source
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

section Exhaustion

open Real Set

/-- A translation invariant ground vector, possibly selected by a small real field. -/
structure ProbeBox (t K μ : ℝ) where
  L : ℕ
  h : ℝ
  E : ℝ
  ψ : Wave (Site L)
  ground : FieldGround t K μ h E L ψ
  uniform : UniformWave ψ
  range : h ∈ Icc (0:ℝ) 1

variable {t K μ : ℝ} {ω : State}

namespace ProbeBox

def state (b : ProbeBox t K μ) := inBox b.L b.ψ
def lines (b : ProbeBox t K μ) (k : Bool) := b.ground.lines k

def pure (ht : 0 < t) {L : ℕ} {ψ : Wave (Site L)} (hg : Ground t K μ L ψ) :
    ProbeBox t K μ :=
  ⟨L,0,energy t K μ L ψ,ψ,hg.toField,hg.invariant ht,⟨le_rfl,zero_le_one⟩⟩

theorem bound (b : ProbeBox t K μ) : b.state ∈ bounded :=
  mem_bounded.mpr (inBox_bound b.ground.unit)

theorem controlled (b : ProbeBox t K μ) (k : Bool) :
    (b.lines k).Controlled (32*(Expansion.B t K μ)^2) (64*Expansion.B t K μ) :=
  b.ground.controlled b.uniform b.range k

theorem compare (b : ProbeBox t K μ) (hw : TI ω) :
    densityEnergy t K μ b.state - 2*b.h*(amplitude b.state).re ≤
      densityEnergy t K μ ω - 2*b.h*(amplitude ω).re + (8*|t|+4*|K|)/(b.L+3:ℝ) :=
  b.ground.compare b.uniform hw

end ProbeBox

structure Exhausts (b : ℕ → ProbeBox t K μ) : Prop where
  large : Tendsto (fun n => (b n).L) atTop atTop
  vanishes : Tendsto (fun n => (b n).h) atTop (𝓝 0)

theorem continuous_amplitude : Continuous amplitude := continuous_apply _

namespace Exhausts

variable {b : ℕ → ProbeBox t K μ} (hb : Exhausts b)
include hb

theorem comp {u : ℕ → ℕ} (hu : Tendsto u atTop atTop) : Exhausts (b ∘ u) :=
  ⟨hb.large.comp hu,hb.vanishes.comp hu⟩

theorem minimizes (hw : Tendsto (fun n => (b n).state) atTop (𝓝 ω)) : Minimizes t K μ ω := by
  constructor
  · refine averaged_limit (ψ:=fun n => (b n).ψ) hb.large (fun n => (b n).ground.unit) ?_
    simp only [fun n => average_eq_of_invariant _ _ (b n).uniform]
    exact hw
  intro η hη
  have he := (continuous_densityEnergy t K μ).continuousAt.tendsto.comp hw
  have ha := Complex.continuous_re.continuousAt.tendsto.comp
    (continuous_amplitude.continuousAt.tendsto.comp hw)
  have h₀ := hb.vanishes.const_mul 2
  have h₁ := he.sub (h₀.mul ha)
  have h₂ := ((tendsto_const_nhds (x:=densityEnergy t K μ η)).sub
    (h₀.mul_const (amplitude η).re)).add ((boundary_zero t K).comp hb.large)
  have hl := le_of_tendsto_of_tendsto h₁ h₂ (Eventually.of_forall fun n => (b n).compare hη)
  simpa only [mul_zero,zero_mul,sub_zero,add_zero] using hl

theorem sublimit : ∃ ω : State, Minimizes t K μ ω ∧ ∃ u : ℕ → ℕ, StrictMono u ∧
    Tendsto (fun n => (b (u n)).state) atTop (𝓝 ω) := by
  obtain ⟨ω,_,u,hu,hw⟩ := bounded_compact.tendsto_subseq
    (x:=fun n => (b n).state) (fun n => (b n).bound)
  exact ⟨ω,(hb.comp hu.tendsto_atTop).minimizes hw,u,hu,hw⟩

theorem local_limit {α : Type} [TopologicalSpace α] {F : ℝ × State → α} {a : α}
    (hc : Continuous F) (he : ∀ ω, Minimizes t K μ ω → F (0,ω) = a) :
    Tendsto (fun n => F ((b n).h,(b n).state)) atTop (𝓝 a) := by
  apply tendsto_of_subseq_tendsto
  intro L hL
  obtain ⟨η,hη,u,hu,hw⟩ := (hb.comp hL).sublimit
  refine ⟨u,?_⟩
  rw [← he _ hη]
  exact hc.continuousAt.tendsto.comp
    ((hb.vanishes.comp (hL.comp hu.tendsto_atTop)).prodMk_nhds hw)

end Exhausts

end Exhaustion


section Selection

open Real Set

variable {t K μ ν : ℝ} {ω : State}

theorem pure_exhausts (ht : 0 < t) {L : ℕ → ℕ} {ψ : ∀ i, Wave (Site (L i))}
    (hL : Tendsto L atTop atTop) (hg : ∀ i, Ground t K μ (L i) (ψ i)) :
    Exhausts (fun i => ProbeBox.pure ht (hg i)) :=
  ⟨hL,tendsto_const_nhds⟩

theorem Minimizes.select_box (hw : Minimizes t K μ ω) (ht : 0 < t)
    {h : ℝ} (hh : 0 < h) (hu : h ≤ 1) (N : ℕ) :
    ∃ b : ProbeBox t K μ, N ≤ b.L ∧ b.h = h ∧
      2*((amplitude ω).re - (amplitude b.state).re) ≤ b.h := by
  have he := ((box_pressure_limit t K μ).sub_const (XY.Square.pressure t K μ)).add (boundary_zero t K)
  rw [sub_self,zero_add] at he
  obtain ⟨L,hl,hL⟩ := ((he.eventually (gt_mem_nhds (sq_pos_of_pos hh))).and
    (eventually_ge_atTop N)).exists
  obtain ⟨E,ψ,hg,hi⟩ := uniform_field ht K μ hh.le L
  let b : ProbeBox t K μ := ⟨L,h,E,ψ,hg,hi,hh.le,hu⟩
  refine ⟨b,hL,rfl,?_⟩
  have hc := b.compare hw.1
  change boxPressure t K μ L - XY.Square.pressure t K μ + (8*|t|+4*|K|)/(L+3:ℝ) < h^2 at hl
  have h₀ : -boxPressure t K μ L ≤ densityEnergy t K μ b.state := UniformWave.lower hi hg.unit _ _ _
  rw [hw.pressure,show b.h = h by rfl] at hc
  change 2*((amplitude ω).re - (amplitude b.state).re) ≤ h
  apply le_of_mul_le_mul_left _ hh
  linarith only [hl,h₀,hc]

theorem Minimizes.select (hw : Minimizes t K μ ω) (ht : 0 < t) :
    ∃ b : ℕ → ProbeBox t K μ, Exhausts b ∧
      ∀ n, 2*((amplitude ω).re-(amplitude (b n).state).re) ≤ (b n).h := by
  have hl (n : ℕ) := hw.select_box ht (h:=1/(n+1:ℝ)) (by positivity)
    ((div_le_one (by positivity)).mpr (by simp)) n
  choose b hb hh he using hl
  refine ⟨b,⟨tendsto_atTop_mono hb tendsto_id,?_⟩,he⟩
  simp_rw [hh]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

end Selection

section ResponseLimit

open Real Set

variable {t K μ ν : ℝ} {ω η : State} {b c : ℕ → ProbeBox t K μ}

/-- Only expectations of number-preserving words have to be fixed. -/
structure Matches (b : ℕ → ProbeBox t K μ) (ω : State) : Prop extends Exhausts b where
  neutral : ∀ w, charge w = 0 → Tendsto (fun n => (b n).state w) atTop (𝓝 (ω w))

theorem Exhausts.matches (hb : Exhausts b) (ha : Agree t K μ) (h : Minimizes t K μ ω) :
    Matches b ω :=
  ⟨hb,fun w hw => hb.local_limit (F := fun p => p.2 w) (by fun_prop)
    (fun η hη => ha _ _ hη h w hw)⟩

namespace Matches

theorem axis (hb : Matches b ω) :
    Tendsto (fun n => G (b n).state) atTop (𝓝 (G ω)) :=
  Complex.continuous_re.continuousAt.tendsto.comp
    (hb.neutral [(0,true),(step false,false)] rfl)

set_option maxHeartbeats 1000000 in
theorem moment (hb : Matches b ω) (k : Bool) {n : ℕ} (hn : Odd n) :
    Tendsto (fun i => ((b i).lines k).moment n) atTop
      (𝓝 (Expansion.probe (Expansion.field t K μ 0) (Expansion.flux t k) n ω)) := by
  simp only [ProbeBox.lines,fun i => (b i).ground.current_moment (b i).uniform k hn]
  apply tendsto_of_subseq_tendsto
  intro u hu
  obtain ⟨η,_,v,hv,he⟩ := (hb.toExhausts.comp hu).sublimit
  have hη : Expansion.Same η ω := by
    intro w hw
    exact tendsto_nhds_unique (tendsto_pi_nhds.mp he w)
      ((hb.neutral w hw).comp (hu.comp hv.tendsto_atTop))
  refine ⟨v,?_⟩
  have hEq := hη.probe_eq (Expansion.field_neutral t K μ) (Expansion.flux_neutral t k) n
  have hPair := (hb.vanishes.comp (hu.comp hv.tendsto_atTop)).prodMk_nhds he
  have hP := ((Expansion.continuous_probe t K μ k n).tendsto (0,η)).comp hPair
  exact hEq ▸ hP

theorem response_diff (hb : Matches b ω) (hc : Matches c ω) (hν : 0 < ν) (k : Bool) :
    Tendsto (fun i => ((b i).lines k).response ν - ((c i).lines k).response ν) atTop (𝓝 0) := by
  have hp := Expansion.B_pos t K μ
  refine Lines.response_match (A:=fun i => (b i).lines k) (B:=fun i => (c i).lines k)
    ?_ ?_ hν (fun i => (b i).controlled k) (fun i => (c i).controlled k) ?_
  · positivity
  · positivity
  intro n hn
  simpa only [sub_self] using (hb.moment k hn).sub (hc.moment k hn)

theorem response_cauchy (hb : Matches b ω) (hν : 0 < ν) (k : Bool) :
    CauchySeq (fun i => ((b i).lines k).response ν) := by
  rw [cauchySeq_iff_tendsto_dist_atTop_0]
  have hp := Expansion.B_pos t K μ
  have he : Tendsto (fun i : ℕ × ℕ =>
      ((b i.1).lines k).response ν - ((b i.2).lines k).response ν) atTop (𝓝 0) := by
    refine Lines.response_match (A:=fun i : ℕ × ℕ => (b i.1).lines k)
      (B:=fun i => (b i.2).lines k) ?_ ?_ hν (fun i => (b i.1).controlled k)
      (fun i => (b i.2).controlled k) ?_
    · positivity
    · positivity
    intro n hn
    have hh := hb.moment k hn
    rw [← prod_atTop_atTop_eq]
    simpa only [sub_self,Function.comp_def] using
      (hh.comp (tendsto_fst (g:=atTop (α:=ℕ)))).sub (hh.comp tendsto_snd)
  simpa only [Real.dist_eq,abs_zero] using he.abs

theorem response_exists (hb : Matches b ω) (hν : 0 < ν) (k : Bool) :
    ∃ P, ∀ c : ℕ → ProbeBox t K μ, Matches c ω →
      Tendsto (fun i => ((c i).lines k).response ν) atTop (𝓝 P) := by
  obtain ⟨P,hp⟩ := cauchySeq_tendsto_of_complete (hb.response_cauchy hν k)
  refine ⟨P,fun c hc => ?_⟩
  simpa only [zero_add,sub_add_cancel] using (hc.response_diff hb hν k).add hp

end Matches
end ResponseLimit

end XY.Square
