module

public import XXZ.CurrentSupport

/-!
# Density perturbations on a face exposed by the current response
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

variable {d₁ d₂ R : ℝ} {w : Observer}

theorem Concert.slopes (h : Concert t μ A V P ε δ T)
    (hc : ContinuousOn V {ω | Minimizes t (2*t) μ ω}) (hv : 0 ≤ v) (hf : Port.Small f v)
    (hr : ∀ w, Arises (base t (2*t) μ) w → |w (Potential f)| ≤ R)
    (hl : ∀ y ∈ ({d₁,d₂} : Set ℝ), ∃ w ω, RealizesAt t (2*t) μ w ω ∧
      score t (2*t) μ V v = v*ordinate ω + V ω ∧ w (Potential f) = y) :
    Slopes (base t (2*t) μ) (fun x => payoff t (v • spins) (Potential f) x + effect T)
      (fun u => fine (base t (2*t) μ) (leftOver T u)) P (score t (2*t) μ V v)
      (score t (2*t) μ V v + R) d₁ d₂ ε δ := by
  refine ⟨((disk_beam hv hf).varies t).add (Varies.const h.chord.local_effect),
    h.chord.variation (base_local ..),?_,?_,?_,fun u _ w hw => h.drift u w hw⟩
  · intro x hx w hw
    obtain ⟨ω,ho,hy⟩ := hw.state
    have hh : x * w (Potential f) ≤ R := by
      refine le_trans (le_abs_self _) ?_
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans (hr w hw)
    simp only [payoff,map_add,map_smul,smul_eq_mul,hy.source]
    linarith only [(abs_lt.mp (h.readout _ hw _ ho hy)).2,score_le hc ho v,hh]
  · intro w hw
    obtain ⟨ω,ho,hy⟩ := hw.state
    simp only [payoff,zero_smul,add_zero,map_add,map_smul,smul_eq_mul,hy.source]
    linarith only [(abs_lt.mp (h.readout _ hw _ ho hy)).2,score_le hc ho v]
  intro x y hr
  obtain ⟨w,ω,⟨hw,hy,ho⟩,he,hx⟩ := hl y hr
  refine ⟨w,hw,?_⟩
  simp only [payoff,map_add,map_smul,smul_eq_mul,hy.source,hx,he]
  linarith only [(abs_lt.mp (h.readout _ hw.arises _ ho hy)).1]

theorem current_zero (ht : 0 ≤ t) (hv : 0 ≤ v) (hx : 0 < x) (hf : Port.Small f v)
    (hb : Balanced f) (hw : RealizesAt t (2*t) μ w ω)
    (h : score t (2*t) μ (entry t μ (feed t e b c) x) v =
      v*ordinate ω + entry t μ (feed t e b c) x ω) :
    w (Potential f) = 0 := by
  obtain ⟨w',hw',hz⟩ := hb.zero hf hv hw.2.2
  obtain ⟨n,R,hr⟩ := hf.loc hv
  let V := entry t μ (feed t e b c) x
  apply Port.equal (c := score t (2*t) μ V v) (D := score t (2*t) μ V v + R)
  intro ε he S
  have ha := feed_probe t e b c
  obtain ⟨P,hp,hh⟩ := concert ha t μ hx (half_pos he)
  let δ := ε/(16*Real.exp P)
  have hd : 0 < δ := by unfold δ; positivity
  have hk : 8*δ*Real.exp P ≤ ε/2 := by unfold δ; field_simp; norm_num
  obtain ⟨ι,hi,T,hu⟩ := hh δ hd
  obtain ⟨W,hW⟩ := hu.recipe ht (disk_beam hv hf) 1
  have hs := hu.slopes (entry_cont ha.patch _ _ hx) hv hf
    (fun u h => (h.passive (base_local ..) (base_self ..)).bound _ n R hr)
    (d₁ := w (Potential f)) (d₂ := 0) (by
      intro y hy
      rcases hy with (rfl|hy)
      · exact ⟨w,ω,hw,h,rfl⟩
      exact ⟨w',ω,hw',h,hz.trans (Set.mem_singleton_iff.mp hy).symm⟩)
  simpa only [show 2*(ε/2) = ε by ring] using certify hW hs hp hd hk S

end Iso

end XY.Square.Pulse
