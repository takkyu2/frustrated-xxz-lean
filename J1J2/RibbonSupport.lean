module

public import J1J2.WingProof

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

open Blue

/-- Linear lower bound r(K) = 0.00115 - 1.7 K per transverse Bragg component across the XY rectangle. -/
def density (K : ℝ) := 0.00115 - 1.7*K

/-- Remaining infrared margin after reserving the target Bragg weight and kernel truncation error. -/
def credit (K g c d e f Q : ℝ) :=
  short target c e + Q - (17110064511885223113/18446744073709551616)*density K -
    0.000001 - Blue.fee.bill K g c d e f / 4

def gap (m K g c d e f Q : ℝ) :=
  credit K g c d e f Q - m*trial.excess K g c d e f

set_option maxHeartbeats 2500000

theorem anis {m b : ℝ} (hk : 0 ≤ K) (hu : K ≤ 1/2000)
    (hl : b ≤ gap m 0 g c d e f Q) (hr : b ≤ gap m (1/2000) g c d e f Q) :
    b ≤ gap m K g c d e f Q := by
  have h := add_nonneg (mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl))
    (mul_nonneg hk (sub_nonneg.mpr hr))
  unfold gap credit density Fee.bill paid Trial.excess at h ⊢
  linarith only [h]

theorem left (hk : 0 ≤ K) (hu : K ≤ 1/2000)
    (hc : |c| ≤ 1/4) (hd : |d| ≤ 1/4)
    (ha : base.active c d e f Q) : 0.019 ≤ gap 2.2 K 0 c d e f Q := by
  apply anis hk hu <;>
    norm_num [gap,credit,density,short,target,Blue.fee,Blue.trial,Fee.bill,paid,Trial.excess,
      Facet.active,base] at ha ⊢ <;>
    linarith only [ha,abs_le.mp hc,abs_le.mp hd]

theorem right (hk : 0 ≤ K) (hu : K ≤ 1/2000)
    (hc : |c| ≤ 1/4) (hd : |d| ≤ 1/4) (he : |e| ≤ 1/4) (hf : |f| ≤ 1/4)
    (ha : Blue.tip.active c d e f Q) : 0 ≤ gap 5.523239 K 0.305 c d e f Q := by
  apply anis hk hu <;>
    norm_num [gap,credit,density,short,target,Blue.fee,Blue.trial,Fee.bill,paid,Trial.excess,
      Facet.active,Blue.tip] at ha ⊢ <;>
    linarith only [ha,abs_le.mp hc,abs_le.mp hd,abs_le.mp he,abs_le.mp hf]

theorem drift (hk : 0 ≤ K) (hu : K ≤ 1/2000) (he : |e| ≤ 1/4) (hf : |f| ≤ 1/4) :
    -0.051 ≤ credit K 0.305 c d e f Q - credit K 0 c d e f Q := by
  have aux (v : ℝ) (h : |v| ≤ 1/4) : |K*v| ≤ 1/8000 := by
    rw [abs_mul,abs_of_nonneg hk]
    exact (mul_le_mul hu h (abs_nonneg _) (by norm_num)).trans (by norm_num)
  norm_num [credit,Fee.bill,paid,Blue.fee]
  linarith only [abs_le.mp he, abs_le.mp hf, abs_le.mp (aux e he), abs_le.mp (aux f hf)]

end Ribbon
end Diamond
end FrustratedXXZ
