module

public import J1J2.DoublePressure
public import J1J2.DoubleGold
public import J1J2.DoubleBlue

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ.Trial.Double

open XY XY.Square XY.Square.RotorBox Matrix Finset

variable {K g : ℝ} {ω : State}

def low (K g : ℝ) := 0.2673892 + 0.0562691*K - g*(0.2110353 + 0.0126182*K)
def high (K g : ℝ) := 0.2622909 + 0.0653394*K - g*(0.1967838 + 0.0170113*K)

theorem low_exact (h : Minimizer (1/2) K g ω) :
    value blue K g ≤ 2*cNN ω + K*dNN ω - g*(2*cDiag ω + K*dDiag ω) :=
  blue_invoice.lower (by unfold Circle; decide +kernel) (by unfold Circle; decide +kernel) h

theorem high_exact (h : Minimizer (1/2) K g ω) :
    value gold K g ≤ 2*cNN ω + K*dNN ω - g*(2*cDiag ω + K*dDiag ω) :=
  gold_invoice.lower (by unfold Circle; decide +kernel) (by unfold Circle; decide +kernel) h

set_option maxHeartbeats 2200000 in
theorem low_le (hk : 0 ≤ K) (hg : 0 ≤ g) (h : Minimizer (1/2) K g ω) :
    low K g ≤ 2*cNN ω + K*dNN ω - g*(2*cDiag ω + K*dDiag ω) := by
  apply le_trans _ (low_exact h)
  norm_num [value,charge,blue,low]
  linarith only [hk,hg,mul_nonneg hk hg]

set_option maxHeartbeats 2200000 in
theorem high_le (hk : 0 ≤ K) (hg : 0 ≤ g) (h : Minimizer (1/2) K g ω) :
    high K g ≤ 2*cNN ω + K*dNN ω - g*(2*cDiag ω + K*dDiag ω) := by
  apply le_trans _ (high_exact h)
  norm_num [value,charge,gold,high]
  linarith only [hk,hg,mul_nonneg hk hg]

end FrustratedXXZ.Trial.Double
