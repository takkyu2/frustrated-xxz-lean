module

public import XXZ.BoardExtreme

/-!
# Rigidity and continuity of the staggered Bragg weight at every easy-axis center
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Axis

open Disk Neel Time CellOrder

variable {X : Type} [Fintype X] {L : ℕ} {U : Op (Site L)}
  {t K a b c s r ε δ : ℝ} {x y : Cell} {A B : Spot}
  {w : Observer} {ω η : State} {V : State → ℝ}


theorem determined (ht : 0 < t) (hk : 2*t < K)
    (h : Pure t K (2*K) 1 ω)
    (hm : ∀ ξ, PeriodicMin t K (2*K) 1 ξ → mag ξ ≤ mag ω)
    (he : Minimizes t K (2*K) η) : bz η = mag ω^2 := by
  have hp : 0 < K := by linarith
  have hc := (negative_bz ht.le hp).cont
  have hr := signed_support ht.le hk
  have hg : ∀ᶠ x in atTop, support t K (fun ω => -bz ω) x = x*mag ω + -(mag ω^2) := by
    filter_upwards [eventually_ge_atTop (2*mag ω)] with x hx
    refine le_antisymm ?_ (by rw [← bragg ht hp h]; exact support_le hc h.min _)
    obtain ⟨v,hv,hh,_⟩ := support_max hc x
    rw [hh]
    have ho := hm v hv
    have ha := mul_nonneg (show 0 ≤ x-mag ω-mag v by linarith only [ho,hx]) (sub_nonneg.mpr ho)
    linarith only [ha,below ht hp hv]
  have hu := hr.rigid hg
  have hf := periodic_of_min he 1
  apply le_antisymm
  · simpa only [mean_of_ti he.1] using above ht hp hf hm
  have hy (x : ℝ) (hx : 0 < x) : -bz η ≤ x*mag ω + -(mag ω^2) := by
    simpa only [mag_ti he.1,mul_zero,zero_add,mean_of_ti he.1,hu _ hx] using support_le hc hf x
  have hh : Tendsto (fun x : ℝ => x*mag ω + -(mag ω^2)) (𝓝[>] 0) (𝓝 (-(mag ω^2))) := by
    simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ))
      (s := Set.Ioi 0))).mul_const (mag ω)).add_const (-(mag ω^2))
  exact neg_le_neg_iff.mp (ge_of_tendsto hh (Eventually.mono self_mem_nhdsWithin fun _ hx => hy _ hx))

theorem common (ht : 0 < t) (hk : 2*t < K) (hw : Minimizes t K (2*K) ω)
    (he : Minimizes t K (2*K) η) : bz ω = bz η := by
  obtain ⟨v,hv,hm⟩ := maximum t K
  exact (determined ht hk hv hm hw).trans (determined ht hk hv hm he).symm

theorem common_limit (ht : 0 < t) (hk : 2*t < K) (hw : Minimizes t K (2*K) ω)
    {z : ℕ → ℝ × ℝ} {v : ℕ → State} (hz : Tendsto z atTop (𝓝 (t,K)))
    (hp : ∀ i, 0 < (z i).1) (hq : ∀ i, 0 < (z i).2)
    (hm : ∀ i, Minimizes (z i).1 (z i).2 (2*(z i).2) (v i)) :
    Tendsto (fun i => bz (v i)) atTop (𝓝 (bz ω)) := by
  apply tendsto_of_subseq_tendsto
  intro f hf
  obtain ⟨η,g,_,hg,he⟩ := ti_subseq (m := v ∘ f) (fun _ => (hm _).1)
  have hh := (hz.comp hf).comp hg.tendsto_atTop
  have ha := continuous_fst.continuousAt.tendsto.comp hh
  have hb := continuous_snd.continuousAt.tendsto.comp hh
  have hu : Minimizes t K (2*K) η :=
    min_limit (ha.prodMk_nhds (hb.prodMk_nhds (hb.const_mul 2))) he (fun _ => hm _)
  rw [common ht hk hw hu]
  exact ⟨g,Instrument.checker_continuity (by dsimp; linarith : 0 < (t,K).2) ha hb he hu
    (fun _ => hp _) (fun _ => hq _) (fun _ => hm _)⟩

theorem continuous (v : ℝ × ℝ → State)
    (hv : ∀ p, Minimizes p.1 p.2 (2*p.2) (v p)) :
    ContinuousOn (fun p => bz (v p)) {p | 0 < p.1 ∧ 2*p.1 < p.2} := by
  rw [continuousOn_iff_continuous_domRestrict]
  apply continuous_iff_continuousAt.mpr
  intro p
  apply tendsto_of_subseq_tendsto
  intro f hf
  have hh := continuous_subtype_val.continuousAt.tendsto.comp hf
  exact ⟨id,common_limit p.2.1 p.2.2 (hv _) hh (fun i => (f i).2.1)
    (fun i => lt_trans (mul_pos (by norm_num) (f i).2.1) (f i).2.2) (fun _ => hv _)⟩

end Axis

end XY.Square.Pulse
