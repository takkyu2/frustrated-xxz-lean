module

public import J1J2.BoxTilt

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix Finset

namespace FiniteSweep

open Neel TorusWindow

variable {X : Type} [Fintype X] {L : ℕ} {ψ φ : Wave (Site L)}
    {t K g a b : ℝ} {U : Op (Site L)} {i j : Site L}

theorem between (he : Even (L+3)) (hg : 0 ≤ g) (hu : g < 1/2)
    {x y : ℝ} (hw : TorusGround (1/2) x g ψ) (hx : x ≠ 1)
    (h₁ : y < level L g 1 / 3) (h₂ : y < zRate g (averaged L ψ)) :
    y < slope (level L g) 1 x := by
  obtain ⟨φ,hφ⟩ := exists_ground he g 1
  rw [slope_def_field]
  rcases lt_or_gt_of_ne hx with h|h
  · have ha := support he hφ x
    rw [level_rate he hg hu hφ] at ha
    rw [lt_div_iff_of_neg (sub_neg.mpr h)]
    linarith only [ha,mul_lt_mul_of_neg_left h₁ (sub_neg.mpr h)]
  rw [lt_div_iff₀ (sub_pos.mpr h)]
  linarith only [support he hw 1,mul_lt_mul_of_pos_left h₂ (sub_pos.mpr h)]

theorem below (he : Even (L+3)) (hg : 0 ≤ g) (hu : g < 1/2)
    {x y : ℝ} (hw : TorusGround (1/2) x g ψ) (hx : x ≠ 1)
    (h₁ : level L g 1 / 3 < y) (h₂ : zRate g (averaged L ψ) < y) :
    slope (level L g) 1 x < y := by
  obtain ⟨φ,hφ⟩ := exists_ground he g 1
  rw [slope_def_field]
  rcases lt_or_gt_of_ne hx with h|h
  · rw [div_lt_iff_of_neg (sub_neg.mpr h)]
    linarith only [support he hw 1,mul_lt_mul_of_neg_left h₂ (sub_neg.mpr h)]
  have ha := support he hφ x
  rw [level_rate he hg hu hφ] at ha
  rw [div_lt_iff₀ (sub_pos.mpr h)]
  linarith only [ha,mul_lt_mul_of_pos_left h₁ (sub_pos.mpr h)]

/-- The isotropic derivative is two-sided on every even torus. -/
theorem finite_derivative (he : Even (L+3)) (hg : 0 ≤ g) (hu : g < 1/2) :
    HasDerivAt (level L g) (level L g 1 / 3) 1 := by
  rw [hasDerivAt_iff_tendsto_slope]
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun b hb => ?_⟩
  · have hd := near (P:=fun u => a < u) he hg hu isOpen_Ioi ha
    filter_upwards [self_mem_nhdsWithin,hd.filter_mono nhdsWithin_le_nhds] with x hx hm
    obtain ⟨ψ,hψ⟩ := exists_ground he g x
    exact between he hg hu hψ hx ha (hm _ hψ)
  have hd := near (P:=fun u => u < b) he hg hu isOpen_Iio hb
  filter_upwards [self_mem_nhdsWithin,hd.filter_mono nhdsWithin_le_nhds] with x hx hm
  obtain ⟨ψ,hψ⟩ := exists_ground he g x
  exact below he hg hu hψ hx hb (hm _ hψ)

theorem finite_limit (hg : 0 ≤ g) (hu : g < 1/2) :
    Tendsto (fun n : ℕ => deriv (level (2*n+1) g) 1)
      atTop (𝓝 (energyDensity g 1 / 3)) := by
  have hj : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun n => by simp only [id]; omega) tendsto_id
  exact (((physical_thermodynamic g 1).comp hj).div_const 3).congr fun n =>
    (finite_derivative (L:=2*n+1) (by exact ⟨n+2,by omega⟩) hg hu).deriv.symm

end FiniteSweep
end FrustratedXXZ
