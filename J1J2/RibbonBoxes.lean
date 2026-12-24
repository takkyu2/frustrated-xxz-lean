module

public import J1J2.RibbonOrder
public import J1J2.TorusXY
public import J1J2.Periodic

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Diamond
open Sector Stencil TorusFee
namespace Ribbon

variable {ω : State} {K g c d e f Q x : ℝ}

open TorusWindow

theorem periodic (hk : 0 ≤ K) (hu : K ≤ 1/2000) (hg : 0 ≤ g) (hv : g ≤ 61/200)
    (hw : Periodic (1/2) K g ω) : bX ω = bY ω ∧ density K ≤ bX ω :=
  hw.order (by norm_num) hk hg (by linarith only [hv]) (fun _ => order hk hu hg hv)

def band := Set.Icc (0:ℝ) (1/2000) ×ˢ Set.Icc (0:ℝ) (61/200)

/-- Convergence of the Bragg mass applies also to varying couplings.
It gives one finite-size threshold for the whole closed rectangle. -/
theorem compact {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L in atTop, Even (L+3) → ∀ p ∈ band, ∀ ψ : Wave (Site L), TorusGround (1/2) p.1 p.2 ψ →
      magnet false ψ = magnetY ψ ∧ density p.1-ε ≤ magnet false ψ := by
  have hc : IsCompact band := isCompact_Icc.prod isCompact_Icc
  have hr : ∀ p ∈ band, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.2 < 1/2 :=
    fun _ hp => ⟨hp.1.1,hp.2.1,hp.2.2.trans_lt (by norm_num)⟩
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
  have hb := order ha.1.1.1 ha.1.1.2 ha.1.2.1 ha.1.2.2 hm
  have hβ : density a.1.1 - ε < bX a.2 := by linarith only [he,hxy,hb]
  have hd : Continuous density := by unfold density; fun_prop
  have hl := (hd.continuousAt.tendsto.comp hw.fst_nhds.fst_nhds).sub (tendsto_const_nhds (x:=ε))
  obtain ⟨n,hn'⟩ := ((hL.sub hl).eventually (lt_mem_nhds (sub_pos.mpr hβ))).exists
  exact (hξ (j n)).2 ⟨xy (b.even n) (b.pos n) (b.vertical n) (b.diag n) (b.upper n)
    (b.ground n),(sub_pos.mp hn').le⟩

theorem uniform {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L in atTop, Even (L+3) → ∀ K g, 0 ≤ K → K ≤ 1/2000 → 0 ≤ g → g ≤ 61/200 →
      ∀ ψ : Wave (Site L), TorusGround (1/2) K g ψ →
        magnet false ψ = magnetY ψ ∧ density K-ε ≤ magnet false ψ := by
  filter_upwards [compact he] with L h hL K g hl hu hg ha
  exact h hL (K,g) ⟨⟨hl,hu⟩,hg,ha⟩

end Ribbon
end Diamond
end FrustratedXXZ
