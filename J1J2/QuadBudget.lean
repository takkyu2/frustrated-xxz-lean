module

public import J1J2.SquareOrder
public import J1J2.CircuitPressure

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Quad

open TorusFee

variable {ω : State} {c d e f K g r X Y Z x : ℝ}

def threshold (K : ℝ) := 0.155*(1-K/0.365)

def trial (K g : ℝ) := 0.268351 + K*0.046621 - g*(0.222085+K*0.008695)
def excess (K g c d e f : ℝ) := 2*c+K*d-g*(2*e+K*f)-trial K g

theorem excess_nonneg (hw : Minimizer (1/2) K g ω) (hk : 0 ≤ K) (hg : 0 ≤ g) :
    0 ≤ excess K g (cNN ω) (dNN ω) (cDiag ω) (dDiag ω) := by
  have h := Trial.local_lower hw (by norm_num : (0:ℝ) ≤ 99/101)
    (by norm_num : (99/101:ℝ)^2+(20/101)^2 = 1)
  unfold Trial.value at h
  unfold excess trial
  linarith only [h,hk,hg,mul_nonneg hg hk]

structure Bounded (c d e f : ℝ) : Prop where
  hc : |c| ≤ 1/4
  hd : |d| ≤ 1/4
  he : |e| ≤ 1/4
  hf : |f| ≤ 1/4

theorem bounded (hw : TI ω) (hb : Balanced ω) :
    Bounded (cNN ω) (dNN ω) (cDiag ω) (dDiag ω) := by
  refine ⟨hb.cnn_cap hw,?_,?_,z_diag_cap hw⟩
  · unfold dNN axialMean
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (z_cap hw (step false)),abs_le.mp (z_cap hw (step true))]
  rw [cDiag,axialMean,← (hb _ (diagonal_ne false).symm).1,
    ← (hb _ (diagonal_ne true).symm).1,abs_le]
  constructor <;> linarith only [abs_le.mp (x_cap hw (diagStep false)),
    abs_le.mp (x_cap hw (diagStep true))]

theorem Bounded.signs (h : Bounded c d e f) (hk : 0 ≤ K) (hu : K ≤ 0.365)
    (hg : 0 ≤ g) (hl : g ≤ 0.155) (ht : 0 ≤ excess K g c d e f) :
    0 ≤ c ∧ 0 ≤ c+K*d-g*(e+K*f) := by
  have hd := abs_le.mp h.hd
  have he := abs_le.mp h.he
  have hf := abs_le.mp h.hf
  have hgk := mul_nonneg hg hk
  have hm : g*K ≤ 0.155*0.365 := mul_le_mul hl hu hk (by norm_num)
  unfold excess trial at ht
  constructor <;> linarith only [ht,hm,hk,hu,hl,mul_le_mul_of_nonneg_left hd.1 hk,
    mul_le_mul_of_nonneg_left hd.2 hk,mul_le_mul_of_nonneg_left he.1 hg,
    mul_le_mul_of_nonneg_left hf.1 hgk,mul_le_mul_of_nonneg_left hf.2 hgk]

def cost (K g c d e f : ℝ) :=
  0.538*(c+K*d-g*(e+K*f)) + 0.3745*(d+K*c) + 0.27725*g*(f+K*e) + 0.00024

theorem Bounded.bill (h : Bounded c d e f) (hk : 0 ≤ K) (hu : K ≤ 0.365)
    (hg : 0 ≤ g) (hl : g ≤ 0.155) (ht : 0 ≤ excess K g c d e f)
    (hm : Moments X Y Z) (r : ℝ) :
    TorusFee.bill K g r c d e f X Y Z ≤
      cost K g c d e f + r^2*(0.538-0.032*g)/(1-2*g) := by
  obtain ⟨hc,ha⟩ := h.signs hk hu hg hl ht
  obtain ⟨hx,hx',hy,hy',hz,hz'⟩ := hm
  unfold TorusFee.bill cost
  apply add_le_add
  · have hb : -1/4 ≤ d+K*c := by
      linarith only [(abs_le.mp h.hd).1,mul_nonneg hk hc]
    have he : |g*(f+K*e)| ≤ 0.155*(1/4+0.365*(1/4)) := by
      rw [abs_mul,abs_of_nonneg hg]
      apply mul_le_mul hl _ (abs_nonneg _) (by norm_num)
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_of_nonneg hk]
      exact add_le_add h.hf (mul_le_mul hu h.he (abs_nonneg _) (by norm_num))
    have hd := abs_le.mp ((abs_mul (Z-0.27725) (g*(f+K*e))).trans_le
      (mul_le_mul (show |Z-0.27725| ≤ 0.00105 by rw [abs_le]; constructor <;> linarith)
        he (abs_nonneg _) (by norm_num)))
    linarith only [hd,hy,mul_le_mul_of_nonneg_left hx' ha,
      mul_nonneg (sub_nonneg.mpr hy') (sub_nonneg.mpr hb)]
  apply div_le_div_of_nonneg_right _ (by linarith)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  linarith only [hx',mul_le_mul_of_nonneg_left
    (show 0.064 ≤ X-2*Y+Z by linarith only [hx,hy',hz]) hg]

end Quad
end FrustratedXXZ
