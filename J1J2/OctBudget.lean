module

public import J1J2.OctVerify
public import J1J2.QuadBudget

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Octet

open Sector

variable {ω : State} {K g c d e f Q x : ℝ}

open Quad TorusFee

def limit (K : ℝ) := 0.215*(1-K/0.46)

theorem triangle (hk : 0 ≤ K) (hl : g ≤ limit K) :
    g ≤ 0.215 ∧ g + 0.45*K ≤ 0.215 := by
  unfold limit at hl
  have he : K/0.46 = (50/23)*K := by ring
  rw [he] at hl
  constructor <;> linarith

theorem signs (h : Bounded c d e f) (hk : 0 ≤ K) (hu : K ≤ 0.46)
    (hg : 0 ≤ g) (hl : g ≤ limit K) (ht : 0 ≤ Quad.excess K g c d e f) :
    0 ≤ c ∧ 0 ≤ c+K*d-g*(e+K*f) := by
  have hd := abs_le.mp h.hd
  have he := abs_le.mp h.he
  have hf := abs_le.mp h.hf
  obtain ⟨hl',ha⟩ := triangle hk hl
  have hgk := mul_nonneg hg hk
  have hm : g*K ≤ 0.215*0.46 := mul_le_mul hl' hu hk (by norm_num)
  unfold Quad.excess Quad.trial at ht
  constructor <;> linarith only [ht,hm,hk,hu,hl',ha,mul_le_mul_of_nonneg_left hd.1 hk,
    mul_le_mul_of_nonneg_left hd.2 hk,mul_le_mul_of_nonneg_left he.1 hg,
    mul_le_mul_of_nonneg_left hf.1 hgk,mul_le_mul_of_nonneg_left hf.2 hgk]

def cost (K g c d e f : ℝ) :=
  0.3557*(c+K*d-g*(e+K*f)) + 0.2844*(d+K*c) + 0.25375*g*(f+K*e) + 0.00014

theorem bill_bound {X Y Z : ℝ} (h : Bounded c d e f) (hk : 0 ≤ K) (hu : K ≤ 0.46)
    (hg : 0 ≤ g) (hl : g ≤ limit K) (ht : 0 ≤ Quad.excess K g c d e f)
    (hm : AxialMoments X Y Z) (r : ℝ) :
    TorusFee.bill K g r c d e f X Y Z ≤
      cost K g c d e f + r^2*(0.3557-0.01995*g)/(1-2*g) := by
  obtain ⟨hc,ha⟩ := signs h hk hu hg hl ht
  have hg' := (triangle hk hl).1
  obtain ⟨hx,hx',hy,hy',hz,hz'⟩ := hm
  unfold TorusFee.bill cost
  apply add_le_add
  · have hb : -1/4 ≤ d+K*c := by
      linarith only [(abs_le.mp h.hd).1,mul_nonneg hk hc]
    have he : |g*(f+K*e)| ≤ 0.215*(1/4+0.46*(1/4)) := by
      rw [abs_mul,abs_of_nonneg hg]
      apply mul_le_mul hg' _ (abs_nonneg _) (by norm_num)
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_of_nonneg hk]
      exact add_le_add h.hf (mul_le_mul hu h.he (abs_nonneg _) (by norm_num))
    have hd := abs_le.mp ((abs_mul (Z-0.25375) (g*(f+K*e))).trans_le
      (mul_le_mul (show |Z-0.25375| ≤ 0.00045 by rw [abs_le]; constructor <;> linarith)
        he (abs_nonneg _) (by norm_num)))
    linarith only [hd,hy,mul_le_mul_of_nonneg_left hx' ha,
      mul_nonneg (sub_nonneg.mpr hy') (sub_nonneg.mpr hb)]
  apply div_le_div_of_nonneg_right _ (by linarith)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  linarith only [hx',mul_le_mul_of_nonneg_left
    (show 0.0399 ≤ X-2*Y+Z by linarith only [hx,hy',hz]) hg]

end Octet
end FrustratedXXZ
