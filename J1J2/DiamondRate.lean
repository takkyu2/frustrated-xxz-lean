module

public import J1J2.DiamondStrip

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


def rate (K g : ℝ) := 0.00115 + 0.11*(0.305-g) - 1.7*K

/-- Moving the affine allowance to the trial coefficients retains the
same dependence on the two physical parameters in the interpolation. -/
def enhanced : Window :=
  { strip with
    β := 0.00115 + 0.11*0.305
    p := {trial with b := trial.b + 1.7*strip.μ/strip.m, h := trial.h - 0.11*strip.μ/strip.m} }

theorem enhanced_eq :
    enhanced.margin K g c d e f Q =
      short target c e + Q - (17110064511885223113/18446744073709551616)*rate K g -
        0.000001 - fee.bill K g c d e f / 4 - 5.523239*trial.excess K g c d e f := by
  simp only [enhanced,strip,Window.margin,Trial.excess,rate]
  ring

set_option maxHeartbeats 1800000

theorem sharp_start0
    (hc : |c| ≤ 1/4) (hd : |d| ≤ 1/4) (he : |e| ≤ 1/4) (hf : |f| ≤ 1/4)
    (ha : start.active c d e f Q) : 0 ≤ enhanced.margin 0 0.255 c d e f Q := by
  norm_num [enhanced_eq,rate,short,target,fee,trial,Fee.bill,paid,Trial.excess,
    Facet.active,start] at ha ⊢
  linarith only [ha,abs_le.mp hc,abs_le.mp hd,abs_le.mp he,abs_le.mp hf]

theorem sharp_start1
    (hc : |c| ≤ 1/4) (hd : |d| ≤ 1/4) (he : |e| ≤ 1/4) (hf : |f| ≤ 1/4)
    (ha : start.active c d e f Q) : 0 ≤ enhanced.margin (1/2000) 0.255 c d e f Q := by
  norm_num [enhanced_eq,rate,short,target,fee,trial,Fee.bill,paid,Trial.excess,
    Facet.active,start] at ha ⊢
  linarith only [ha,abs_le.mp hc,abs_le.mp hd,abs_le.mp he,abs_le.mp hf]

theorem sharp_tip0
    (hc : |c| ≤ 1/4) (hd : |d| ≤ 1/4) (he : |e| ≤ 1/4) (hf : |f| ≤ 1/4)
    (ha : tip.active c d e f Q) : 0 ≤ enhanced.margin 0 0.305 c d e f Q := by
  norm_num [enhanced_eq,rate,short,target,fee,trial,Fee.bill,paid,Trial.excess,
    Facet.active,tip] at ha ⊢
  linarith only [ha,abs_le.mp hc,abs_le.mp hd,abs_le.mp he,abs_le.mp hf]

theorem sharp_tip1
    (hc : |c| ≤ 1/4) (hd : |d| ≤ 1/4) (he : |e| ≤ 1/4) (hf : |f| ≤ 1/4)
    (ha : tip.active c d e f Q) : 0 ≤ enhanced.margin (1/2000) 0.305 c d e f Q := by
  norm_num [enhanced_eq,rate,short,target,fee,trial,Fee.bill,paid,Trial.excess,
    Facet.active,tip] at ha ⊢
  linarith only [ha,abs_le.mp hc,abs_le.mp hd,abs_le.mp he,abs_le.mp hf]

theorem enhanced_margin (hk : 0 ≤ K) (hk' : K ≤ 1/2000) (hg : 0.255 ≤ g) (hg' : g ≤ 0.305)
    (hc : |c| ≤ 1/4) (hd : |d| ≤ 1/4) (he : |e| ≤ 1/4) (hf : |f| ≤ 1/4)
    (hl : start.active c d e f Q) (hr : tip.active c d e f Q) :
    0 ≤ enhanced.margin K g c d e f Q := by
  apply Window.join (l:=0.255) (u:=0.305) (by decide) hg hg' (by norm_num)
  · exact Window.sweep hk hk' (sharp_start0 hc hd he hf hl) (sharp_start1 hc hd he hf hl)
  exact Window.sweep hk hk' (sharp_tip0 hc hd he hf hr) (sharp_tip1 hc hd he hf hr)

theorem rate_lower (hk : K ≤ 1/2000) (hg : g ≤ 0.305) : 3/10000 ≤ rate K g := by
  unfold rate
  linarith only [hk,hg]

end Blue

end Diamond
end FrustratedXXZ
