module

public import J1J2.TorusXY
public import J1J2.Crown

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix

def lowerCurve (K : ℝ) := Crown.frontier K

theorem band_range {K : ℝ} (hk : 0 ≤ K) (_hu : K ≤ 0.63) : lowerCurve K ≤ 0.259 := by
  exact Crown.frontier_le hk

theorem band_order {K g : ℝ} {ω : State}
    (hk : 0 ≤ K) (hu : K ≤ 0.63) (hg : 0 ≤ g) (hl : g ≤ lowerCurve K)
    (hw : Ground (1/2) K g ω) : 2*(1/5000) ≤ bX ω + bY ω :=
  Crown.order hk hu hg hl hw

namespace TorusWindow

variable {N : ℕ → ℕ} {φ : ∀ n, Wave (Site (N n))} {q : Bool} {ω : State}
  {t K g : ℝ} {u v w : ℕ → ℝ}

theorem compact_x {S : Set (ℝ × ℝ)} (hc : IsCompact S)
    (hr : ∀ p ∈ S, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 < 1/2)
    {β : ℝ} (hb : ∀ p ∈ S, ∀ ξ, Ground (1/2) p.1 p.2 ξ → 2*β ≤ bX ξ+bY ξ)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L in atTop, Even (L+3) → ∀ p ∈ S, ∀ ψ : Wave (Site L), TorusGround (1/2) p.1 p.2 ψ →
      magnet false ψ = magnetY ψ ∧ β-ε ≤ magnet false ψ := by
  by_contra hn
  rw [not_eventually] at hn
  obtain ⟨M,hM,h⟩ := exists_seq_forall_of_frequently hn
  simp only [not_forall,exists_prop] at h
  choose p hp using fun n => (h n).2
  choose ξ hξ using fun n => (hp n).2
  obtain ⟨a,ha,j,hj,hw⟩ := (hc.prod bounded_compact).tendsto_subseq
    (x:=fun n => (p n,inBox (M n) (ξ n)))
    (fun n => ⟨(hp n).1,mem_bounded.mpr (inBox_bound (hξ n).1.1)⟩)
  have hv n := hr _ (hp n).1
  have b : Boxes (M ∘ j) (fun n => ξ (j n)) (fun _ => 1/2)
      (fun n => (p (j n)).1) (fun n => (p (j n)).2) :=
    ⟨hM.comp hj.tendsto_atTop,fun n => (h _).1,fun n => by norm_num,
      fun n => (hv _).1,fun n => (hv _).2.1,fun n => (hv _).2.2,fun n => (hξ _).1⟩
  have hm := b.minimum (ω:=a.2) hw.snd_nhds tendsto_const_nhds hw.fst_nhds.fst_nhds
    hw.fst_nhds.snd_nhds
  have hL := (b.components (ω:=a.2) hw.snd_nhds tendsto_const_nhds hw.fst_nhds.fst_nhds
    hw.fst_nhds.snd_nhds (hr _ ha.1).2.2 (by norm_num)).1
  have hxy : bX a.2 = bY a.2 := by
    change bX a.2 = bX (XY.phase Complex.I a.2)
    rw [b.rotation (ω:=a.2) hw.snd_nhds]
  have hβ : β-ε < bX a.2 := by linarith only [he,hxy,hb _ ha.1 a.2 hm]
  obtain ⟨n,hn'⟩ := (hL.eventually (lt_mem_nhds hβ)).exists
  exact (hξ (j n)).2 ⟨xy (b.even n) (b.pos n) (b.vertical n) (b.diag n) (b.upper n)
    (b.ground n),hn'.le⟩

def region := {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ 0.63 ∧ 0 ≤ p.2 ∧ p.2 ≤ lowerCurve p.1}

theorem arc_limit {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L in atTop, Even (L+3) → ∀ K g, 0 ≤ K → K ≤ 0.63 → 0 ≤ g → g ≤ lowerCurve K →
      ∀ ψ : Wave (Site L), TorusGround (1/2) K g ψ →
      magnet false ψ = magnetY ψ ∧ 1/5000-ε ≤ magnet false ψ := by
  have hc : IsCompact region := by
    have hclosed : IsClosed region := by
      unfold region lowerCurve Crown.frontier Crown.ceiling
      exact (isClosed_le continuous_const continuous_fst).inter
        ((isClosed_le continuous_fst continuous_const).inter
          ((isClosed_le continuous_const continuous_snd).inter
            (isClosed_le continuous_snd (by fun_prop))))
    apply ((isCompact_Icc (a:=(0:ℝ)) (b:=0.63)).prod
      (isCompact_Icc (a:=(0:ℝ)) (b:=0.259))).of_isClosed_subset hclosed
    rintro p ⟨hl,hu,hg,ha⟩
    exact ⟨⟨hl,hu⟩,hg,ha.trans (band_range hl hu)⟩
  have hr : ∀ p ∈ region, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 < 1/2 := by
    rintro p ⟨hl,hu,hg,ha⟩
    exact ⟨hl,hg,(ha.trans (band_range hl hu)).trans_lt (by norm_num)⟩
  have ht := compact_x hc hr (β:=1/5000)
    (fun _ hp _ h => band_order hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 h) he
  filter_upwards [ht] with L h hL K g hl hu hg ha
  exact h hL (K,g) ⟨hl,hu,hg,ha⟩

end TorusWindow
end FrustratedXXZ
