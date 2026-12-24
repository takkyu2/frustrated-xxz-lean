module

public import XXZ.Radial

/-!
# Collective hopping tests controlling the scalar on the positive Switch.root
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Selection

open Switch XY.Square.Dynamic Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

open Real
variable {X ι κ : Type} [Fintype X] [Fintype ι] [Fintype κ]
variable {v : ι → Wave X} {σ τ : Config X} {m : Table X}

variable {t K μ : ℝ} {η : State} {a : Series t K μ η} {C z r : ℝ}


def radiusSq (m : Table X) (B : Op X) := (moment m (Bᴴ*B)).re

theorem radius_family (v : ι → Wave X) (B : Op X) :
    radiusSq (family v) B = ∑ i, mass (B *ᵥ v i) := by
  simp only [radiusSq,moment_family,Complex.re_sum,ev_square,Complex.ofReal_re]

theorem radius_nn (hm : Rep m) (B : Op X) : 0 ≤ radiusSq m B := by
  obtain ⟨v,rfl⟩ := hm
  rw [radius_family]
  exact sum_nonneg fun _ _ => mass_nonneg _

theorem radius_shift (hm : m ∈ ensembles X) (B : Op X) (z : ℝ) :
    radiusSq m (B - (z:ℂ) • 1) =
      radiusSq m B - 2*z*(moment m B).re + z^2 := by
  have hh := ensemble_empty hm
  obtain ⟨v,rfl⟩ := ensemble_family hm
  rw [family_empty,← Complex.ofReal_one,Complex.ofReal_inj] at hh
  simp only [radius_family,shifted_mass,sum_add_distrib,sum_sub_distrib,← mul_sum,hh,
    moment_family,Complex.re_sum,mul_one]

theorem gain_wide {L : ℕ} {m : Table (Site L)} (hm : m ∈ ensembles (Site L)) (R : ℕ) :
    0 ≤ gain m (wide L R false) := by
  rw [wide,gain_scale,collective,gain_sum]
  exact mul_nonneg (inv_nonneg.mpr (volume_pos _).le) (sum_nonneg fun _ _ => gain_nn hm _ _)

theorem radius_root {L : ℕ} {m : Table (Site L)} (hm : m ∈ ensembles (Site L))
    (hz : 0 ≤ z) (R : ℕ) :
    radiusSq (Switch.root (Diag.prob m)) (shiftWide L R false z) ≤
    radiusSq m (shiftWide L R false z) + gain m ((wide L R false)ᴴ * wide L R false) := by
  rw [shiftWide,radius_shift (Switch.root_mem (Switch.prob_law hm)),radius_shift hm]
  have hh := mul_nonneg hz (gain_wide hm R)
  unfold gain at *
  unfold radiusSq
  linarith

theorem radius_mul (hm : m ∈ ensembles X) (x : X) (B : Op X) :
    |(moment m (ladder x true * B)).re| ≤ √(radiusSq m B) := by
  have hh := ensemble_empty hm
  obtain ⟨v,rfl⟩ := ensemble_family hm
  rw [family_empty,← Complex.ofReal_one,Complex.ofReal_inj] at hh
  rw [moment_family,Complex.re_sum,radius_family]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have he (i) : |(ev (v i) (ladder x true * B)).re| ≤ √(mass (v i)) * √(mass (B *ᵥ v i)) := by
    have hd := br_abs (ladder x false *ᵥ v i) (B *ᵥ v i)
    rw [br_mul,ladder_adj,Bool.not_false] at hd
    exact hd.trans (mul_le_mul_of_nonneg_right (sqrt_le_sqrt (ladder_contracts _ _ _))
      (sqrt_nonneg _))
  refine (sum_le_sum fun i _ => he i).trans ?_
  have ht := Real.sum_sqrt_mul_sqrt_le univ (fun i => mass_nonneg (v i))
    (fun i => mass_nonneg (B *ᵥ v i))
  rwa [hh,sqrt_one,one_mul] at ht

theorem gain_test (hm : m ∈ ensembles X) (x : X) (B : Op X) (z : ℝ) :
    z * gain m (ladder x true) ≤ gain m (ladder x true * B) +
      (√(radiusSq (Switch.root (Diag.prob m)) (B-(z:ℂ) • 1)) + √(radiusSq m (B-(z:ℂ) • 1))) := by
  have hh := abs_le.mp (radius_mul hm x (B-(z:ℂ) • 1))
  have hk := abs_le.mp (radius_mul (Switch.root_mem (Switch.prob_law hm)) x (B-(z:ℂ) • 1))
  simp only [mul_sub,mul_smul_comm,mul_one,moment_sub,moment_smul,Complex.sub_re,
    Complex.re_ofReal_mul] at hh hk
  unfold gain
  linarith only [hh.2,hk.1]

theorem gain_wide_mix {L : ℕ} (m : Table (Site L)) (R : ℕ) (x : Site L) :
    gain m (ladder x true * wide L R false) =
      (volume R)⁻¹ * ∑ i, gain m (hop x (project L (liftSite R i))) := by
  rw [wide,Matrix.mul_smul,gain_scale,collective,mul_sum,gain_sum]
  rfl

theorem gain_wide_gram {L : ℕ} (m : Table (Site L)) (R : ℕ) :
    gain m ((wide L R false)ᴴ * wide L R false) =
      (volume R)⁻¹ * ∑ i, gain m (ladder (project L (liftSite R i)) true * wide L R false) := by
  conv => lhs; arg 2; lhs; rw [wide,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    collective,conjTranspose_sum]
  rw [smul_mul_assoc,gain_scale,sum_mul,gain_sum]
  simp only [ladder_adj,Bool.not_false,Function.comp_apply]


end XY.Square.Selection
