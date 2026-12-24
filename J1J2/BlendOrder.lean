module

public import J1J2.BlendLiminf
public import J1J2.BlendLow
public import J1J2.Periodic
public import J1J2.StoneOutTipBound
public import J1J2.StoneOutRootBound
public import J1J2.StoneGlenTipBound
public import J1J2.StoneGlenRootBound
public import J1J2.StonePlainTipBound
public import J1J2.StonePlainRootBound
public import J1J2.StoneHillTipBound
public import J1J2.StoneSeaBaseBound
public import J1J2.StoneSeaCrestBound
public import J1J2.StoneSlopeRootBound
public import J1J2.StoneRidgeBound
public import J1J2.StoneRidgeRootBound

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Blend

variable {I : Type} [Fintype I] {K g c d e f : ℝ} {ω : State}

namespace Chart

theorem certificates : Proofs :=
  ⟨lowTip, lowJoin,
   lowFloeTip, lowFloeRoot,
   lowLakeTip, lowLakeRoot,
   lowGulfTip, lowGulfRoot,
   StoneOutTip.bound, StoneOutRoot.bound,
   StoneGlenTip.bound, StoneGlenRoot.bound,
   StonePlainTip.bound, StonePlainRoot.bound,
   StoneHillTip.bound, StoneSeaBase.bound,
   StoneSeaCrest.bound, StoneSlopeRoot.bound,
   StoneRidge.bound, StoneRidgeRoot.bound⟩

end Chart

/-- The same estimate holds for the two transverse components together
in every translation-invariant energy-density minimizer. -/
theorem order (hk : 0 ≤ K) (hu : K ≤ 19/25) (hg : 0 ≤ g) (hv : g ≤ frontier K)
    (hw : Ground (1/2) K g ω) : 2*(1/5000) ≤ bX ω + bY ω :=
  Chart.cover Chart.certificates hk hu hg hv hw

/-- Only periodic limits are assumed to have come from even tori. -/
theorem periodic (hk : 0 ≤ K) (hu : K ≤ 19/25) (hg : 0 ≤ g) (hv : g ≤ frontier K)
    (hw : Periodic (1/2) K g ω) : bX ω = bY ω ∧ 1/5000 ≤ bX ω :=
  hw.order (by norm_num) hk hg ((Blend.range hk hv).trans_lt (by norm_num))
    fun _ => order hk hu hg hv

theorem uniform {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ L in atTop, Even (L+3) → ∀ K g, 0 ≤ K → K ≤ 19/25 → 0 ≤ g → g ≤ frontier K →
      ∀ ψ : Wave (Site L), TorusGround (1/2) K g ψ →
        TorusWindow.magnet false ψ = TorusWindow.magnetY ψ ∧
        1/5000-ε ≤ TorusWindow.magnet false ψ :=
  Chart.boxes Chart.certificates he

theorem sequence {N : ℕ → ℕ}
    {φ : ∀ n, Wave (Site (N n))} {u v : ℕ → ℝ}
    (hN : Tendsto N atTop atTop)
    (h : ∀ n, Even (N n+3) ∧ 0 ≤ u n ∧ u n ≤ 19/25 ∧ 0 ≤ v n ∧
      v n ≤ frontier (u n) ∧ TorusGround (1/2) (u n) (v n) (φ n)) :
    1/5000 ≤ liminf (fun n => TorusWindow.magnet false (φ n)) atTop :=
  Chart.sequence Chart.certificates hN h

end Blend
end FrustratedXXZ
