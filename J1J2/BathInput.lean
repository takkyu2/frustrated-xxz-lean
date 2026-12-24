module

public import J1J2.Correlations
public import J1J2.ReferencePoint
public import XXZ.BathFormula

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

variable {L n : ℕ} {t K g r A B : ℝ} {ω : State} {p : Site L}

/-- Restrict to one of the diagonal sublattices. Translations in both lattice
directions act by translations before pullback. -/
def tiltGrid : Cell ↪ Cell where
  toFun x := (x.1 + x.2,x.1 - x.2)
  inj' := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    simp only [Prod.mk.injEq] at h ⊢
    omega

theorem tilt_ti (h : TI ω) : TI (pull tiltGrid ω) := by
  apply h.pull
  intro x y
  ext <;> simp [tiltGrid] <;> ring

theorem cluster_tilt (hw : TI ω) : 2*cDiag ω - dDiag ω ≤ 1143/3200 := by
  have he := cluster_ti (tilt_ti hw)
  have hs (a) : tiltGrid (step a) = diagStep a := by
    cases a <;> simp [tiltGrid,step,diagStep]
  have hz : tiltGrid 0 = 0 := by simp [tiltGrid]
  simpa only [cNN,dNN,cDiag,dDiag,axialMean,zPair,joint,pair,rho,pull_apply,relabel_cons,
    relabel_nil,hs,hz,sub_eq_add_neg] using he

theorem transverse_tilt (hw : TI ω) : 2*cDiag ω + dDiag ω ≤ 1/4 := by
  have he (a : Bool) := (joint_bounds hw (diagonal_ne a).symm).2.2
  unfold cDiag dDiag axialMean zPair
  linarith only [he true,he false]

theorem trial_tilt (hw : TI ω) (hk : 0 ≤ K) (hu : K ≤ 1) :
    2*cDiag ω + K*dDiag ω ≤ 0.3036 - 0.0536*K := by
  have he : 2*cDiag ω ≤ 0.3036 := by linarith only [cluster_tilt hw,transverse_tilt hw]
  linarith only [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left (transverse_tilt hw) hk]

theorem trial_bath (hk : 0 ≤ K) (hu : K ≤ 1) (hg : 0 ≤ g)
    (hw : Minimizer (1/2) K g ω) (hr : 0 < r) (hr' : 3*r^2 < 1) :
    Bath.formula K 1 1 r / 2 - g*(0.3036-0.0536*K) ≤
      2*cNN ω + K*dNN ω - g*(2*cDiag ω + K*dDiag ω) := by
  obtain ⟨v,hv⟩ := physical_exists (1/2) K 0
  have hm := hw.2 _ hv.twist_min.1
  have h0 := zero_density (1/2) K (twist v)
  have he := Bath.plane (by norm_num : (0:ℝ) ≤ 1/2) hk hr hr'
  rw [show 2*(1/2:ℝ) = 1 by norm_num] at he
  rw [corr_density,corr_density] at hm
  rw [corr_density,hv.reference.pressure] at h0
  linarith only [hm,he,h0,mul_le_mul_of_nonneg_left (trial_tilt hv.twist_min.1 hk hu) hg]

theorem bath_lower (hk : 0 ≤ K) (hu : K ≤ 1) (hg : 0 ≤ g)
    (hw : Minimizer (1/2) K g ω) (hb : Balanced ω) (hr : 0 < r) (hr' : 3*r^2 < 1) :
    Bath.formula K 1 1 r / 2 - g*(0.8036+0.1964*K) ≤
      (1-2*g)*(2*cNN ω + K*dNN ω) := by
  have he := trial_bath hk hu hg hw hr hr'
  have hx := mul_le_mul_of_nonneg_left (hb.diagonal hw.1) hg
  have hz := mul_le_mul_of_nonneg_left (z_diagonal hw.1) (mul_nonneg hk hg)
  linarith only [he,hx,hz]

end FrustratedXXZ
