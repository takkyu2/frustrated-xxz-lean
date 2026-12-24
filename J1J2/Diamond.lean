module

public import J1J2.DiamondPressure
public import J1J2.TorusCompact
public import J1J2.OvalTip
public import J1J2.OvalJoin

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Diamond

open Sector Stencil TorusFee

variable {ω : State} {K g c d e f Q x : ℝ}

namespace Blue


theorem order (hk : 0 ≤ K) (hk' : K ≤ 1/2000) (hg : 0 ≤ g) (hg' : g ≤ 61/200)
    (hw : Ground (1/2) K g ω) :
    2*(1/5000) ≤ bX ω + bY ω := by
  rcases le_total g 0.255 with h|h
  · apply band_order hk (by linarith only [hk']) hg _ hw
    unfold lowerCurve Crown.frontier Crown.ceiling
    have hs : K/0.63 ≤ 1/100 := (div_le_iff₀ (by norm_num)).mpr (by linarith only [hk'])
    have hp : 0 ≤ K/0.63 := div_nonneg hk (by norm_num)
    generalize K/0.63 = x at hs hp ⊢
    have hd : 0 ≤ 1-x := by linarith only [hs]
    linarith only [h,hs,mul_nonneg hp hd]
  exact transverse OvalJoin.checked OvalTip.checked hk hk' h
    (by linarith only [hg']) hw

theorem uniform {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L in atTop, Even (L+3) → ∀ K g, 0 ≤ K → K ≤ 1/2000 → 0 ≤ g → g ≤ 61/200 →
      ∀ ψ : Wave (Site L), TorusGround (1/2) K g ψ →
        TorusWindow.magnet false ψ = TorusWindow.magnetY ψ ∧
        1/5000-ε ≤ TorusWindow.magnet false ψ := by
  have ht := TorusWindow.compact_x
    ((isCompact_Icc (a:=(0:ℝ)) (b:=1/2000)).prod (isCompact_Icc (a:=(0:ℝ)) (b:=61/200)))
    (fun _ h => ⟨h.1.1,h.2.1,h.2.2.trans_lt (by norm_num)⟩)
    (β:=1/5000) (fun _ h _ hw => order h.1.1 h.1.2 h.2.1 h.2.2 hw) he
  filter_upwards [ht] with L h hL K g hl hu hg ha
  exact h hL (K,g) ⟨⟨hl,hu⟩,hg,ha⟩

end Blue

end Diamond
end FrustratedXXZ
