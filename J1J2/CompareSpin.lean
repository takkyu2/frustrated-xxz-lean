module

public import J1J2.Exchange
public import J1J2.Correlations

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

variable {ω : State} {K g : ℝ}

theorem zRate_corr (ω : State) (g : ℝ) :
    zRate g (twist ω) = -2*(dNN ω-g*dDiag ω) := by
  rw [zRate,physical_twist]
  simp only [density,bondMean,Fintype.sum_bool,dNN,dDiag,axialMean,zPair,pair,rho]
  ring

theorem Minimizer.corr_plane (hw : Minimizer (1/2) K g ω) (hk : K < 1) :
    dNN ω-g*dDiag ω ≤ cNN ω-g*cDiag ω := by
  have h := hw.ground.plane_rate (by linarith)
  rw [physical_twist,corr_density,zRate_corr] at h
  linarith only [h]

theorem Minimizer.corr_axis (hw : Minimizer (1/2) K g ω) (hk : 1 < K) :
    cNN ω-g*cDiag ω ≤ dNN ω-g*dDiag ω := by
  have h := hw.ground.axis_rate (by linarith)
  rw [physical_twist,corr_density,zRate_corr] at h
  linarith only [h]

end FrustratedXXZ
