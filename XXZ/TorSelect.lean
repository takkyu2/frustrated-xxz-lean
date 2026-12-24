module

public import XXZ.TorBound
public import XXZ.Number

/-!
# Full-space ground vectors on an auxiliary cofinal family
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Momentum

open Finset Instrument Pulse.Axis

variable {L : ℕ} {t K r x z d : ℝ} {ω : State} {ψ : Wave (Site L)} {m : ℤ}

structure Selected (t K : ℝ) (ω : State) : Prop where
  realizes : ∃ (l : ℕ → ℕ) (φ : ∀ i, Wave (Site (l i))),
    Tendsto l atTop atTop ∧ Tendsto (fun i => inBox (l i) (φ i)) atTop (𝓝 ω) ∧
      ∀ i, Even (l i + 3) ∧ Ground t K (2*K) (l i) (φ i) ∧ ∃ m, HasCount m (φ i)

theorem select (t K : ℝ) : ∃ ω, Selected t K ω := by
  let L := fun n : ℕ => 2*n+1
  have hl : Tendsto L atTop atTop := tendsto_atTop_mono (fun n => show n ≤ 2*n+1 by omega) tendsto_id
  choose φ m hg hn using fun i => sector_ground t K (2*K) (L i)
  obtain ⟨ω,_,u,hu,hω⟩ := bulk_subseq L φ hl hg
  exact ⟨ω,⟨L ∘ u,fun i => φ (u i),hl.comp hu.tendsto_atTop,hω,fun i =>
    ⟨⟨u i+2,by simp only [Function.comp_apply,L]; omega⟩,hg _,m _,hn _⟩⟩⟩

theorem Selected.min (h : Selected t K ω) (ht : 0 < t) : Minimizes t K (2*K) ω := by
  obtain ⟨l,φ,hl,hw,hg⟩ := h.realizes
  exact bulk_minimizes ht ⟨l,φ,hl,fun i => (hg i).2.1,hw⟩

theorem Selected.symm (h : Selected t K ω) : Symmetric ω := by
  obtain ⟨l,φ,hl,hw,hg⟩ := h.realizes
  intro w hw'
  refine tendsto_nhds_unique (tendsto_pi_nhds.mp hw w)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i => ?_))
  obtain ⟨m,hm⟩ := (hg i).2.2
  exact (hm.neutral _ (by rw [diff_relabel]; exact hw')).symm

theorem Selected.bounds (h : Selected t K ω) (ht : 0 < t) (hk : 0 ≤ K)
    (q : Bool) (hj : 0 < Instrument.weight q t K) :
    Realized (kernel q ω) (offset q t K ω / Instrument.weight q t K)
      (slope q t K ω / Instrument.weight q t K) := by
  obtain ⟨l,φ,hl,hw,hg⟩ := h.realizes
  refine ⟨l,_,_,_,fun i => structureFactor q (φ i),hl,
    (kernel_cont q).continuousAt.tendsto.comp hw,
    ((offset_cont q t K).continuousAt.tendsto.comp hw).div_const _,
    ((slope_cont q t K).continuousAt.tendsto.comp hw).div_const _,?_⟩
  intro i
  obtain ⟨he,hv,m,hm⟩ := hg i
  exact result he ht hk hv hm q hj

theorem Selected.closed (h : Selected t K ω)
    {P : State → Prop} (hc : IsClosed {η | P η})
    (hf : ∀ {L : ℕ} {ψ : Wave (Site L)} {m : ℤ}, Even (L+3) →
      Ground t K (2*K) L ψ → HasCount m ψ → P (inBox L ψ)) : P ω := by
  obtain ⟨l,φ,hl,hw,hg⟩ := h.realizes
  refine hc.mem_of_tendsto hw (Eventually.of_forall fun i => ?_)
  obtain ⟨he,hv,m,hm⟩ := hg i
  exact hf he hv hm

end XY.Square.Momentum
