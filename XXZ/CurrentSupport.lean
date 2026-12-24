module

public import XXZ.Concert

/-!
# Half-plane support for the full contact minus the current response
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

open Spectral
variable {z : ℂ} {D E : Spot}

open Disk Ray
variable {H Z : BulkOp} {Ω : Set ℂ} {e : Bool} {f : Mask}
  {ι : Type} [Fintype ι] {T : ι → Tone} {P δ ε : ℝ}

theorem Concert.recipe (h : Concert t μ (feed t e b c) V P ε δ T)
    (ht : 0 ≤ t) (hh : Beam H Z Ω) (m : ℝ) :
    ∃ W, Recipe (base t (2*t) μ) W (fun x => payoff t H Z x + effect T)
      (fun u => fine (base t (2*t) μ) (leftOver T u)) P m Ω := by
  obtain ⟨_,hb⟩ := hh.mode t
  exact ⟨_,h.chord.recipe (base_local ..) (base_self ..) hb (hh.sym t)
    (hh.runs ht h.chord h.amplitude) m⟩

theorem Concert.static (h : Concert t μ A V P ε δ T)
    (hc : ContinuousOn V {ω | Minimizes t (2*t) μ ω}) (m : ℝ) :
    Static (base t (2*t) μ) (fun x => payoff t 0 spins x + effect T)
      (fun u => fine (base t (2*t) μ) (leftOver T u))
      (score t (2*t) μ V) m P ε δ := by
  refine ⟨(main_beam.varies t).add (Varies.const h.chord.local_effect),
    h.chord.variation (base_local ..),?_,?_,fun u _ w hw => h.drift u w hw⟩
  · intro x _ w hw
    obtain ⟨ω,ho,hy⟩ := hw.state
    rw [payoff,add_zero,map_add,map_add,map_smul,smul_eq_mul,hy.source]
    linarith only [(abs_lt.mp (h.readout _ hw _ ho hy)).2,score_le hc ho x]
  intro x _
  obtain ⟨ω,ho,he,_⟩ := score_max hc x
  obtain ⟨w,hw,hy⟩ := rapid_state ho
  refine ⟨w,hw,?_⟩
  rw [payoff,add_zero,map_add,map_add,map_smul,smul_eq_mul,hy.source,he]
  linarith only [(abs_lt.mp (h.readout _ hw.arises _ ho hy)).1]

theorem current_support (ht : 0 ≤ t) (μ : ℝ) (e : Bool) (b c : ℝ) (hv : 0 < v) :
    Envelope (score t (2*t) μ (entry t μ (feed t e b c) v)) := by
  have ha := feed_probe t e b c
  have hc := entry_cont ha.patch t μ hv
  apply periodic (score_cont hc)
  intro m _ ε he
  obtain ⟨P,hp,hh⟩ := concert ha t μ hv he
  refine ⟨P,hp,?_⟩
  intro δ hd
  obtain ⟨ι,hi,T,h⟩ := hh δ hd
  obtain ⟨W,hw⟩ := h.recipe ht main_beam m
  exact hw.access (h.static hc m) (score_cont hc) hd

end Iso

end XY.Square.Pulse
