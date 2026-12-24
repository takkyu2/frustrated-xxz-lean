module

public import J1J2.RibbonSupport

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

/-- Interpolate the reciprocals of the two distinct energy multipliers;
strict convexity of the scalar infrared cost compensates for the change of multiplier between the endpoints. -/
def weight (t : ℝ) := (1-t)*5.523239 + t*2.2

def curvature : ℝ :=
  0.305^2*(4*0.0591 - 2*0.00249286 - 0.02249429)/(4*0.39)

set_option maxHeartbeats 2500000

theorem credit_curve {t : ℝ} (hu : t ≤ 1) :
    (1-0.61*t)*(credit K (0.305*t) c d e f Q -
      ((1-t)*credit K 0 c d e f Q + t*credit K 0.305 c d e f Q)) =
        t*(1-t)*curvature := by
  unfold credit Fee.bill paid
  have ht : 1-2*(0.305*t) ≠ 0 := by linarith only [hu]
  have hh := div_mul_cancel₀ ((Blue.fee.P:ℝ)/100000000 -
    (0.305*t)*(Blue.fee.B/100000000) - (0.305*t)^2*(Blue.fee.H/100000000)) ht
  norm_num [Blue.fee,curvature] at hh ⊢
  linarith only [hh]

theorem multiplier {t : ℝ} (hl : 0 ≤ t) (hu : t ≤ 1) :
    0 < weight t ∧ 5.523239*(1-0.61*t) ≤ weight t := by
  unfold weight
  constructor <;> linarith only [hl,hu]

theorem reserve {t : ℝ} (hl : 0 ≤ t) (hu : t ≤ 1) :
    t*(1-t)*(5.523239*0.0124) ≤ weight t * (credit K (0.305*t) c d e f Q -
      ((1-t)*credit K 0 c d e f Q + t*credit K 0.305 c d e f Q)) := by
  have ht : 0 < 1-0.61*t := by linarith only [hu]
  have hc : 0.0124 ≤ curvature := by norm_num [curvature]
  have h := mul_le_mul_of_nonneg_left hc (mul_nonneg hl (sub_nonneg.mpr hu))
  rw [← credit_curve (K:=K) (c:=c) (d:=d) (e:=e) (f:=f) (Q:=Q) hu] at h
  have hn := nonneg_of_mul_nonneg_right ((mul_nonneg (mul_nonneg hl
    (sub_nonneg.mpr hu)) (by norm_num : (0:ℝ) ≤ 0.0124)).trans h) ht
  linarith only [h,mul_le_mul_of_nonneg_right (multiplier hl hu).2 hn]

theorem combine {t : ℝ} (hl : 0 ≤ t) (hu : t ≤ 1)
    (hk : 0 ≤ K) (hv : K ≤ 1/2000) (he : |e| ≤ 1/4) (hf : |f| ≤ 1/4)
    (ha : 0.019 ≤ gap 2.2 K 0 c d e f Q)
    (hb : 0 ≤ gap 5.523239 K 0.305 c d e f Q)
    (hp : 0 ≤ Blue.trial.excess K (0.305*t) c d e f) :
    0 ≤ credit K (0.305*t) c d e f Q := by
  have hi := sub_nonneg.mpr hu
  have h1 := mul_le_mul_of_nonneg_left ha hi
  have h2 := mul_nonneg hl hb
  have h3 := mul_le_mul_of_nonneg_left (drift (Q:=Q) (c:=c) (d:=d) hk hv he hf) (mul_nonneg hl hi)
  have h4 := reserve (K:=K) (c:=c) (d:=d) (e:=e) (f:=f) (Q:=Q) hl hu
  have h5 : 0 ≤ (1-t)*(1-t) := mul_nonneg hi hi
  apply nonneg_of_mul_nonneg_right _ (multiplier hl hu).1
  unfold weight at h4 ⊢
  unfold gap at h1 h2
  unfold Trial.excess at h1 h2 hp
  linarith only [h1,h2,h3,h4,h5,hi,hp]

end Ribbon
end Diamond
end FrustratedXXZ
