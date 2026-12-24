module

public import XXZ.CellOrder

/-!
# Rigidity for a periodic extremum aligned with the real transverse axis
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace CellOrder

open Finset

variable {L : ℕ} {t K μ : ℝ} {ω η ξ : State} {x y : Cell} {u v w : Word Cell}

open Pulse Pulse.Port Pulse.Iso Selection

theorem transverse_top (ht : 0 < t) (hk : 0 < K) (hb : K ≤ 2*t)
    (hw : Minimizes t K (2*K) ω) (hz : bz ω = 0)
    (hc : condensate ω = (amplitude ω).re^2) (hn : 0 ≤ (amplitude ω).re) :
    transverse ω = M t K (2*K) := by
  rcases (M_nonneg t K (2*K)).eq_or_lt with he|hp
  · apply le_antisymm hw.le_M
    rw [transverse_eq hw.1.1,← he]
    positivity
  have hr : Region t K (2*K) := ⟨ht,hb,by linarith,hp⟩
  obtain ⟨η,hs,he,ha,hl⟩ := select_series ht hw
  have hv : (amplitude η).re = (amplitude ω).re := by
    refine le_antisymm ((Complex.re_le_norm _).trans ?_) hl
    exact le_of_sq_le_sq ((amplitude_le he.1).trans_eq (ha.condensed.symm.trans hc)) hn
  have hu : AlignedState t K (2*K) η :=
    ⟨hs,he,by rw [hv,← ha.condensed,hc],hn.trans hl⟩
  have hg : Good t K (2*K) (turnY η) :=
    ⟨⟨η,hu,rfl⟩,Zflat.transfer hw (turn_min he)
      (fun u h => (ha u h).trans (phase_neutral (by simp : ‖-Complex.I‖ = 1) η u h).symm)
      (flat_bz ht.le hk hw hz)⟩
  rw [← hg.maximal hr,turn_ord he,transverse_eq hw.1.1,transverse_eq he.1.1,hv]

theorem Pure.on_axis (h : Pure t K (2*K) L ω) (ht : 0 < t) (hk : 0 < K) (hb : K ≤ 2*t)
    (hl : Even (L+3)) (hη : Minimizes t K (2*K) η) (hm : transverse η = M t K (2*K))
    (hz : ∀ x, (corr ω x x).re = 1/2) (hr : (amplitude ω).im = 0)
    (hn : 0 ≤ (amplitude ω).re) : ω = η := by
  have hc : condensate (cellMean L ω) = (amplitude (cellMean L ω)).re^2 := by
    rw [h.condensed ht hk.le,h.mean_b ht hk.le,Complex.sq_norm,Complex.normSq_apply,hr]
    ring
  have hx := transverse_top ht hk hb h.min.2 (h.clear ht hk hl hz) hc (by rwa [h.mean_b ht hk.le])
  have hu : |K| ≤ 2*t := (abs_of_pos hk).trans_le hb
  have he := Upper.maximizer_unique ht hu
    (show cellMean L ω ∈ Upper.top t K (2*K) from ⟨h.min.2,hx⟩) ⟨hη,hm⟩
  exact (h.identify (top_clusters ht hu h.min.2 hx)).symm.trans he

end CellOrder

end XY.Square
