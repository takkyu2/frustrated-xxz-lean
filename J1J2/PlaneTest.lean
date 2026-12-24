module

public import J1J2.BathInput

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

variable {L n : ℕ} {t K g r A B : ℝ} {ω : State} {p : Site L}

variable {C D H β : ℝ}

def capA (K g c D H : ℝ) := c + K*D + (1+K)*g*H
def capB (K c D : ℝ) := D + K*c

theorem corner_cost {e f y : ℝ} (hk : 0 ≤ K) (hk' : K ≤ 1)
    (hy : -1 ≤ y) (hy' : y ≤ 1)
    (he : 1/4-H ≤ e) (hh : 1/4 ≤ H) (hf : |f| ≤ 1/4) :
    -e-K*f+(f+K*e)*y ≤ (1+K)*H := by
  have h1 : 0 ≤ 1-K*y := by
    linarith only [hk',mul_le_mul_of_nonneg_left hy' hk]
  have h2 : 1-K*y ≤ 1+K := by linarith only [mul_le_mul_of_nonneg_left hy hk]
  have h3 : f*(y-K) ≤ 1/4*(1+K) := by
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_mul hf (abs_le.mpr (by constructor <;> linarith)) (abs_nonneg _) (by norm_num)
  linarith only [h3,mul_le_mul_of_nonneg_left he h1,
    mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr hh)]

theorem forced_majorant (hk : 0 ≤ K) (hk' : K ≤ 1) (hg : 0 ≤ g) (hu : g < 1/2)
    (hw : TI ω) (hb : Balanced ω) (hc : C ≤ cNN ω) (hd : dNN ω ≤ D)
    (hh : 1/4 ≤ H) (hh' : 1/2-2*C ≤ H) :
    Majorant ω K g (capA K g (cNN ω) D H / (1-2*g)) (capB K (cNN ω) D / (1-2*g)) := by
  intro x y hx hx' hy hy'
  have he := corner_cost hk hk' (by linarith : -1 ≤ y)
    (hy'.trans (pow_le_one₀ hx hx')) (by linarith only [hc,hh',hb.diagonal hw] :
      1/4-H ≤ cDiag ω) hh (z_diag_cap hw)
  rw [radial_eq hb,div_mul_eq_mul_div,← add_div,mul_div_cancel₀ _ (by linarith)]
  unfold costScalar capA capB
  linarith only [mul_le_mul_of_nonneg_left he hg,mul_le_mul_of_nonneg_left hd hk,
    mul_le_mul_of_nonneg_left hd hx]

theorem plane_test (hk : 0 ≤ K) (hk' : K ≤ 1) (hg : 0 ≤ g) (hu : g < 1/2)
    (hw : Minimizer (1/2) K g ω) (hb : Balanced ω) (hc : C ≤ cNN ω) (hd : dNN ω ≤ D)
    (hc0 : 0 ≤ C) (hd0 : 0 ≤ D) (hh : 1/4 ≤ H) (hh' : 1/2-2*C ≤ H)
    (hr : 0 < r) (hs : 0.489+0.373*K ≤ 4*r*(1-2*g))
    (hprice : 0.489*capA K g C D H + 0.373*capB K C D ≤
      (1-2*g)*(4*r*(C-β)-0.489*r^2)) :
    β ≤ bx ω := by
  have h1 : 0 < 1-2*g := by linarith
  have h2 := hc0.trans hc
  have h3 : 0 ≤ H := by linarith
  have ht := (forced_majorant hk hk' hg hu hw.1 hb hc hd hh hh').atom hk hg hu hw hr
    (by unfold capA; positivity) (by unfold capB; positivity)
  rw [hb.near_eq] at ht
  apply le_trans _ ht
  rw [le_sub_comm,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ h1
  rw [add_mul,mul_right_comm _ (0.373:ℝ),div_mul_cancel₀ _ h1.ne',
    mul_right_comm _ (0.489:ℝ),add_mul,div_mul_cancel₀ _ h1.ne']
  unfold capA capB at hprice ⊢
  linarith only [hprice,mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hc)]

end FrustratedXXZ
