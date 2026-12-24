module

public import J1J2.Law

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix

open Neel Pulse.Axis
variable {ω α : State} {t K g : ℝ}

theorem zero_density (t K : ℝ) (ω : State) :
    density t K 0 ω = Square.densityEnergy t K (2*K) ω + K/2 := by
  simp only [density,bondMean,Square.densityEnergy,rho,pairs,joint,pair,corr,Fintype.sum_bool]
  ring

theorem Ground.reference (h : Ground t K 0 ω) :
    Square.Minimizes t K (2*K) (twist ω) := by
  refine ⟨h.twist_min.1,fun u hu => ?_⟩
  have he := h.twist_min.2 _ hu
  rwa [zero_density,zero_density,add_le_add_iff_right] at he

theorem Ground.plane_eq (h : Ground t K 0 ω) (ht : 0 < t) (hk : 0 ≤ K) :
    bX ω + bY ω = condensate (twist ω) := by
  have hw := h.reference.1
  have hu := phase_ti hw Complex.norm_I
  have hx : Tendsto (fun L => sample L (transverseKernel (twist ω))) atTop (𝓝 (bx (twist ω))) :=
    (kernel_pos false hw).limit (kernel_le false hw)
  have hy : Tendsto (fun L => sample L (transverseKernel (XY.phase Complex.I (twist ω))))
      atTop (𝓝 (bySpin (twist ω))) := (kernel_pos false hu).limit (kernel_le false hu)
  have he := (oneBody_kernel hw).limit (oneBody_bound hw.1)
  have hc : Gram.weight (oneBody (twist ω)) = condensate (twist ω) := by
    simp only [Gram.weight,condensate,square_window hw]
  rw [x_twist] at hx
  rw [y_twist] at hy
  rw [hc,transverse_pair hw (half_rho ht hk h.reference)] at he
  simp only [sample_add] at he
  exact tendsto_nhds_unique (hx.add hy) he

theorem bz_eq (h : TI ω) : bZ ω = bz (twist ω) :=
  (z_twist ω).symm.trans (atom_z (twist_ti h))

theorem zero_rate (ω : State) : zRate 0 ω = centeredZ (twist ω) + 1/2 := by
  have hr : rho (twist ω) = rho ω := twist_diag ω 0
  simp only [zRate,physical,bondMean,centeredZ,pairs,Fintype.sum_bool,hr,twist_joint]
  unfold pair rho
  ring

def radiusSq := Neel.radius (1/2)^2

theorem isotropic_min (h : Ground (1/2) 1 0 ω) :
    Square.Minimizes (1/2) (2*(1/2)) (2*(2*(1/2))) (twist ω) := by
  norm_num
  simpa using h.reference

theorem isotropic_sum (h : Ground (1/2) 1 0 ω) : bX ω + bY ω + bZ ω = radiusSq := by
  rw [h.plane_eq (by norm_num) (by norm_num),bz_eq h.1,
    Corner.law (by norm_num : (0:ℝ) < 1/2) (isotropic_min h),radiusSq,Neel.radius]
  ring

theorem affine_law (ha : Neel.Top (1/2) α) (hb : 0 ≤ Cusp.bonus α)
    (h : Ground (1/2) 1 0 ω) :
    radiusSq * zRate 0 ω + Cusp.bonus α * bZ ω =
      radiusSq * (centeredZ α + 1/2) := by
  rw [zero_rate,bz_eq h.1,radiusSq]
  linarith only [all_law (by norm_num : (0:ℝ) < 1/2) ha hb (isotropic_min h)]

theorem relative_rate (ha : Neel.Top (1/2) α)
    (hb : 0 ≤ Cusp.bonus α) (h : Ground (1/2) 1 0 ω) :
    radiusSq * (3*zRate 0 ω - physical (1/2) 1 0 ω) =
      Cusp.bonus α * (radiusSq - 3*bZ ω) := by
  have hx := affine_law ha hb h.swap_x
  have hy := affine_law ha hb h.swap_y
  rw [swapX_bZ h.1] at hx
  rw [swapY_bZ h.1] at hy
  rw [← sum_rate h.1]
  linarith only [hx,hy,affine_law ha hb h,
    congrArg (Cusp.bonus α * ·) (isotropic_sum h)]

theorem gap_source (hr : 0 < radiusSq) :
    ∃ D : ℝ, 0 < D ∧ ∀ ω, Ground (1/2) 1 0 ω →
      3*zRate 0 ω - physical (1/2) 1 0 ω = D * (radiusSq - 3*bZ ω) := by
  obtain ⟨α,ha⟩ := top_exists (1/2)
  have hm : 0 < Square.M (1/2) (2*(1/2)) (2*(2*(1/2))) := by
    refine lt_of_le_of_ne (Square.M_nonneg _ _ _) fun he => ?_
    rw [radiusSq,Neel.radius,← he] at hr
    norm_num at hr
  have hd := Cusp.bonus_pos (by norm_num : (0:ℝ) < 1/2) ha hm
  refine ⟨Cusp.bonus α / radiusSq,by positivity,fun ω hw => ?_⟩
  rw [div_mul_eq_mul_div,eq_div_iff hr.ne',mul_comm]
  exact relative_rate ha hd.le hw

end FrustratedXXZ
