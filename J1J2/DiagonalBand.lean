module

public import J1J2.PlaneTest
public import J1J2.CircuitPressure

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

variable {K g : ℝ} {ω : State}

namespace Band

def lo (K g c D E f : ℝ) := c+K*D-g*(E+K*f)-min 0 (g*(f+K*E))
def hi (K g c D E f : ℝ) := D+K*c+g*(f+K*E)+min 0 (g*(f+K*E))

theorem affine {D E : ℝ}
    (hk : 0 ≤ K) (hk' : K ≤ 1) (hg : 0 ≤ g) (hu : g < 1/2)
    (hb : Balanced ω) (hd : dNN ω ≤ D) (he : E ≤ cDiag ω) :
    Majorant ω K g (lo K g (cNN ω) D E (dDiag ω)/(1-2*g))
      (hi K g (cNN ω) D E (dDiag ω)/(1-2*g)) := by
  intro x y hx hx' hy hy'
  have hx2 : y ≤ x := by nlinarith
  have he' := mul_le_mul_of_nonneg_left he
    (show 0 ≤ g*(1-K*y) by
      apply mul_nonneg hg
      linarith only [mul_le_mul_of_nonneg_left (hx2.trans hx') hk, hk'])
  have hd' := mul_le_mul_of_nonneg_left hd (add_nonneg hk hx)
  have hs (z : ℝ) : z*y ≤ z*x - min 0 z*(1-x) := by
    rcases le_total 0 z with h|h
    · rw [min_eq_left h,zero_mul,sub_zero]
      exact mul_le_mul_of_nonneg_left hx2 h
    rw [min_eq_right h]
    linarith only [mul_le_mul_of_nonpos_left hy h]
  rw [radial_eq hb,div_mul_eq_mul_div,← add_div,mul_div_cancel₀ _ (by linarith)]
  unfold costScalar lo hi
  linarith only [hs (g*(dDiag ω+K*E)),he',hd']

theorem integrated {c D E f F : ℝ} (hk : K ≤ 1/2) (hg : 0 ≤ g)
    (hf : f ≤ F) (hF : 0 ≤ F+K*E) :
    0.489*lo K g c D E f+0.373*hi K g c D E f ≤
    0.489*(c+K*D-g*(E+K*F))+0.373*(D+K*c+g*(F+K*E)) := by
  have h1 := mul_nonneg (show 0 ≤ 0.257-0.489*K by linarith)
    (mul_nonneg hg (sub_nonneg.mpr hf))
  have h2 := mul_nonneg hg (sub_nonneg.mpr hf)
  unfold lo hi
  rcases le_total 0 (g*(f+K*E)) with h|h
  · rw [min_eq_left h]
    linarith only [h1,h2]
  rw [min_eq_right h]
  linarith only [h1,mul_nonneg hg hF]

/-- Linear upper boundary for a second easy-plane subregion exploiting the two shared corners of each diagonal. -/
def edge (K : ℝ) := 0.08 - 0.3*K

def C : ℝ := 0.125724
def D : ℝ := 1143/3200-2*C
def E : ℝ := 2*C-1/4
def F : ℝ := 1/4-2*E

set_option maxHeartbeats 900000 in
theorem trial (hk : 0 ≤ K) (hl : g ≤ edge K) :
    (1-2*g)*(2*C+K*D) + g*(1/2+K/4) ≤ Trial.value K g (143/145) (24/145) := by
  unfold Trial.value D C
  unfold edge at hl
  linarith only [sq_nonneg (K-0.06),hk,hl,mul_le_mul_of_nonneg_left hl hk]

theorem floor (hk : 0 ≤ K) (hg : 0 ≤ g) (hl : g ≤ edge K)
    (hw : Minimizer (1/2) K g ω) (hb : Balanced ω) : C ≤ cNN ω := by
  have he := Trial.local_lower hw (by norm_num : (0:ℝ) ≤ 143/145)
    (by norm_num : (143/145:ℝ)^2+(24/145)^2 = 1)
  have hh := trial hk hl
  unfold edge at hl
  have hm : 2*C+K*D ≤ 2*cNN ω+K*dNN ω := by
    apply le_of_mul_le_mul_left _ (show 0 < 1-2*g by linarith)
    linarith only [he,hh,mul_le_mul_of_nonneg_left (hb.diagonal hw.1) hg,
      mul_le_mul_of_nonneg_left (z_diagonal hw.1) (mul_nonneg hg hk)]
  unfold D at hm
  apply le_of_mul_le_mul_left _ (show 0 < 2-2*K by linarith)
  linarith only [hm,mul_le_mul_of_nonneg_left (cluster_ti hw.1) hk]

theorem price {c : ℝ} (hk : 0 ≤ K) (hg : 0 ≤ g) (hl : g ≤ edge K) (hc : C ≤ c) :
    0.489*(c+K*D-g*(E+K*F))+0.373*(D+K*c+g*(F+K*E)) ≤
    (1-2*g)*(4*0.513*(c-1/5000)-0.489*0.513^2) := by
  unfold edge at hl
  have hs := mul_nonneg (show 0 ≤ 4*0.513*(1-2*g)-0.489-0.373*K by linarith)
    (sub_nonneg.mpr hc)
  unfold F E D C
  unfold C at hs
  linarith only [hs,hl,mul_nonneg hg hk,hk]

theorem atom (hk : 0 ≤ K) (hg : 0 ≤ g) (hl : g ≤ edge K)
    (hw : Minimizer (1/2) K g ω) (hb : Balanced ω) : 1/5000 ≤ bx ω := by
  have hc := floor hk hg hl hw hb
  have hd : dNN ω ≤ D := by unfold D; linarith only [hc,cluster_ti hw.1]
  have he : E ≤ cDiag ω := by unfold E; linarith only [hc,hb.diagonal hw.1]
  have hf : dDiag ω ≤ F := by unfold F; linarith only [he,transverse_tilt hw.1]
  have hp := (integrated (by unfold edge at hl; linarith : K ≤ 1/2) hg hf
    (show 0 ≤ F+K*E by unfold F E C; linarith) (c:=cNN ω) (D:=D)).trans (price hk hg hl hc)
  unfold edge at hl
  have hu : g < 1/2 := by linarith
  have hv : 0 < 1-2*g := by linarith
  have h1 : 0 ≤ lo K g (cNN ω) D E (dDiag ω) := by
    unfold lo
    apply sub_nonneg.mpr
    apply (min_le_left _ _).trans
    have ht : E + K*dDiag ω ≤ 1 := by
      unfold E C
      linarith only [mul_le_mul_of_nonneg_left (abs_le.mp (z_diag_cap hw.1)).2 hk,hl,hg]
    unfold D C
    unfold C at hc
    linarith only [hc,hl,hk,mul_le_mul_of_nonneg_left ht hg]
  have h2 : 0 ≤ hi K g (cNN ω) D E (dDiag ω) := by
    have ht : -1/4 ≤ dDiag ω + K*E := by
      unfold E C
      linarith only [(abs_le.mp (z_diag_cap hw.1)).1,hk]
    have ht' : -1/50 ≤ g*(dDiag ω+K*E) := by
      linarith only [mul_le_mul_of_nonneg_left ht hg,hk,hl]
    have hmin := le_min (by norm_num : (-1:ℝ)/50 ≤ 0) ht'
    have hk0 := mul_nonneg hk ((by unfold C; norm_num : 0 ≤ C).trans hc)
    unfold hi D C
    linarith only [ht',hmin,hk0]
  have ht := (affine hk (by linarith) hg hu hb hd he).atom hk hg hu hw
    (by norm_num : (0:ℝ) < 0.513) (div_nonneg h1 hv.le) (div_nonneg h2 hv.le)
  rw [hb.near_eq] at ht
  apply le_trans _ ht
  rw [le_sub_comm,div_le_iff₀ (by norm_num)]
  apply le_of_mul_le_mul_right _ hv
  rw [add_mul,mul_right_comm _ (0.373:ℝ),div_mul_cancel₀ _ hv.ne',
    mul_right_comm _ (0.489:ℝ),add_mul,div_mul_cancel₀ _ hv.ne']
  linarith only [hp]

end Band
end FrustratedXXZ
