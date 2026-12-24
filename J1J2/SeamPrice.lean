module

public import J1J2.Physical
public import J1J2.StreamXYBound
public import J1J2.StreamLowBound
public import J1J2.StreamHalfBound
public import J1J2.StreamHighBound

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

namespace Seam

open XY Matrix Finset SquareBand
open scoped MatrixOrder

open XY.Square XY.Square.Neel

theorem pressure {η g : ℝ} (hk : 0 ≤ η) (hg : 0 ≤ g) :
    max (max (268315455+η*57217430-g*(208403675+η*9245668))
      (266857543+η*60664206-g*(204361765+η*10177862)))
      (max (264633035+η*64478974-g*(199039420+η*12905912))
        (262880000+η*67143464-g*(195675058+η*15950177))) ≤
      -energyDensity g η * 500000000 := by
  obtain ⟨ω,hw⟩ := minimizer_exists (1/2) η g
  rw [energy_eq, ← hw.value, corr_density]
  refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
  · have h := SampleXY.lower hw hk hg
    norm_num [cost, SampleXY.price, Terms.atPoint] at h
    linarith only [h]
  · have h := SampleLow.lower hw hk hg
    norm_num [cost, SampleLow.price, Terms.atPoint] at h
    linarith only [h]
  · have h := SampleHalf.lower hw hk hg
    norm_num [cost, SampleHalf.price, Terms.atPoint] at h
    linarith only [h]
  · have h := SampleHigh.lower hw hk hg
    norm_num [cost, SampleHigh.price, Terms.atPoint] at h
    linarith only [h]


end Seam

end FrustratedXXZ
