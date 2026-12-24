module

public import XXZ.Bundle

/-!
# A real correlation coordinate on a family of complex columns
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


def coord (v : ι → Wave X) (j : ι) (σ : Config X) :=
  (v j σ).re / rad (family v) σ

def mark (v : ι → Wave X) (j k : ι) (σ : Config X) :=
  coord v j σ * coord v k σ

theorem coord_le (v : ι → Wave X) (j : ι) (σ) : |coord v j σ| ≤ 1 := by
  rw [coord,abs_div]
  exact div_le_one_of_le₀ (((Complex.abs_re_le_norm _).trans (rad_col v j σ)).trans
    (le_abs_self _)) (abs_nonneg _)

theorem mark_le (v : ι → Wave X) (j k : ι) (σ) : |mark v j k σ| ≤ 1 := by
  rw [mark,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (coord_le _ _ _)).trans (coord_le _ _ _)

theorem coord_val (v : ι → Wave X) (j : ι) (σ) :
    rad (family v) σ * coord v j σ = (v j σ).re := by
  rw [coord]
  by_cases h : rad (family v) σ = 0
  · have hu := norm_le_zero_iff.mp ((rad_col v j σ).trans_eq h)
    simp [h,hu]
  exact mul_div_cancel₀ _ h

theorem coord_close (v : ι → Wave X) (j : ι) (σ τ) :
    Switch.affinityAt (Diag.prob (family v)) σ τ * |coord v j σ - coord v j τ| ≤
      fault (family v) σ τ := by
  refine le_trans ?_ ((Complex.abs_re_le_norm _).trans (angular_bound v j σ τ))
  rw [Complex.sub_re,Complex.re_ofReal_mul,Complex.re_ofReal_mul,
    ← coord_val v j σ,← coord_val v j τ]
  have hn : 0 ≤ rad (family v) σ * rad (family v) τ := mul_nonneg (rad_nn ..) (rad_nn ..)
  change rad (family v) σ * rad (family v) τ * |_ - _| ≤ _
  rw [← abs_of_nonneg hn,← abs_mul]
  exact le_of_eq (congrArg abs (by ring))

theorem mark_close (v : ι → Wave X) (j k : ι) (σ τ) :
    Switch.affinityAt (Diag.prob (family v)) σ τ * |mark v j k σ - mark v j k τ| ≤
      2 * fault (family v) σ τ := by
  have he : mark v j k σ - mark v j k τ =
      (coord v j σ - coord v j τ) * coord v k σ +
        coord v j τ * (coord v k σ - coord v k τ) := by unfold mark; ring
  rw [he,two_mul]
  have hh := abs_add_le ((coord v j σ - coord v j τ) * coord v k σ)
    (coord v j τ * (coord v k σ - coord v k τ))
  rw [abs_mul,abs_mul] at hh
  refine (mul_le_mul_of_nonneg_left (hh.trans (add_le_add
    (mul_le_of_le_one_right (abs_nonneg _) (coord_le _ _ _))
    (mul_le_of_le_one_left (abs_nonneg _) (coord_le _ _ _))))
      (mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))).trans ?_
  rw [mul_add]
  exact add_le_add (coord_close _ _ _ _) (coord_close _ _ _ _)

theorem mark_estimate (v : ι → Wave X) (j k : ι) (σ τ) :
    |Switch.affinityAt (Diag.prob (family v)) σ τ * mark v j k σ -
      (v j σ).re * (v k τ).re| ≤ fault (family v) σ τ := by
  let w := Switch.affinityAt (Diag.prob (family v)) σ τ
  have hw : 0 ≤ w := mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  have he : w * mark v j k σ - (v j σ).re * (v k τ).re =
      coord v j σ * (w * (coord v k σ - coord v k τ)) := by
    rw [← coord_val v j σ,← coord_val v k τ,mark]
    change rad (family v) σ * rad (family v) τ * _ - _ =
      _ * (rad (family v) σ * rad (family v) τ * _)
    ring
  rw [he,abs_mul,abs_mul,abs_of_nonneg hw]
  exact (mul_le_of_le_one_left (mul_nonneg hw (abs_nonneg _)) (coord_le _ _ _)).trans
    (coord_close _ _ _ _)

theorem wedge (v : ι → Wave X) (j k : ι) (σ τ) :
    |(v j σ).re * (v k τ).re - (v k σ).re * (v j τ).re| ≤ 2 * fault (family v) σ τ := by
  have hh := mark_estimate v j k σ τ
  have hk := mark_estimate v k j σ τ
  rw [mark,mul_comm (coord v k σ),← mark] at hk
  rw [two_mul]
  exact (abs_sub_le _ _ _).trans (add_le_add ((abs_sub_comm _ _).le.trans hh) hk)


end XY.Square.Selection
