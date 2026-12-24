module

public import XXZ.SwapFlow

/-!
# Control of column directions by the defect in Hellinger affinity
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

def rad (m : Table X) (σ : Config X) := √(Diag.prob m σ)

def ang (m : Table X) (σ τ : Config X) :=
  √(2 * Switch.deviation m σ τ)

theorem rad_nn (m : Table X) (σ) : 0 ≤ rad m σ := sqrt_nonneg _

theorem rad_sq (hm : Rep m) (σ) : rad m σ ^ 2 = Diag.prob m σ :=
  sq_sqrt (Diag.nonneg hm _)

theorem rad_sum (hm : m ∈ ensembles X) : ∑ σ, rad m σ ^ 2 = 1 := by
  simp only [rad_sq (ensemble_family hm),Diag.mass_one hm]

theorem rad_col (v : ι → Wave X) (i : ι) (σ) : ‖v i σ‖ ≤ rad (family v) σ := by
  rw [rad,Diag.prob_family]
  exact le_sqrt_of_sq_le (single_le_sum (fun j _ => sq_nonneg ‖v j σ‖) (mem_univ i))

theorem ang_sq (hm : Rep m) (σ τ) : ang m σ τ ^ 2 = 2 * Switch.deviation m σ τ := by
  have he : 0 ≤ Switch.deviation m σ τ :=
    sub_nonneg.mpr (abs_le.mp (Switch.cosine_bound hm _ _)).2
  exact sq_sqrt (by positivity)

theorem size_shift (a b : ℂ) (x y : ℝ) :
    ‖(x:ℂ)*a - (y:ℂ)*b‖^2 =
      x^2 * ‖a‖^2 + y^2 * ‖b‖^2 - 2 * x*y * (conj a*b).re := by
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.conj_re,Complex.conj_im]
  ring

theorem angular_equal (v : ι → Wave X) (σ τ : Config X) :
    ∑ i, ‖(rad (family v) τ:ℂ)*v i σ - (rad (family v) σ:ℂ)*v i τ‖^2 =
      (rad (family v) σ * rad (family v) τ * ang (family v) σ τ)^2 := by
  have hm := rep_family v
  have ha := Switch.deviation_product hm σ τ
  change rad (family v) σ * rad (family v) τ * _ = rad (family v) σ * rad (family v) τ - _ at ha
  simp only [size_shift,sum_sub_distrib,sum_add_distrib,← mul_sum,← Diag.prob_family,
    ← Complex.re_sum,← Diag.entry_family]
  rw [mul_pow,ang_sq hm,← rad_sq hm,← rad_sq hm]
  linear_combination -2 * rad (family v) σ * rad (family v) τ * ha

theorem angular_bound (v : ι → Wave X) (i) (σ τ : Config X) :
    ‖(rad (family v) τ:ℂ)*v i σ - (rad (family v) σ:ℂ)*v i τ‖ ≤
      rad (family v) σ * rad (family v) τ * ang (family v) σ τ := by
  apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (rad_nn ..) (rad_nn ..)) (show 0 ≤ ang (family v) σ τ from sqrt_nonneg _))
  rw [← angular_equal]
  exact single_le_sum (f := fun j => ‖(rad (family v) τ:ℂ)*v j σ -
    (rad (family v) σ:ℂ)*v j τ‖^2) (fun j _ => sq_nonneg _) (mem_univ i)

theorem rad_diff (v : ι → Wave X) (i) (σ τ : Config X) :
    ‖v i σ‖ * rad (family v) τ ≤ ‖v i τ‖ * rad (family v) σ +
      rad (family v) σ * rad (family v) τ * ang (family v) σ τ := by
  have he := angular_bound v i σ τ
  have hh := (norm_sub_norm_le _ _).trans he
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (rad_nn ..)] at hh
  linarith only [hh]

theorem pairwise {x y a b c d s r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ha' : a ≤ x) (hb' : b ≤ y) (hs : 0 ≤ s) (hr : 0 ≤ r)
    (he : a*y ≤ c*x + s) (hf : b*x ≤ d*y + r) :
    2*(a*b) ≤ a*c + s + (b*d + r) := by
  rcases hx.eq_or_lt with hx|hx
  · have := le_antisymm (ha'.trans_eq hx.symm) ha
    rw [this]
    simpa using add_nonneg hs (add_nonneg (mul_nonneg hb hd) hr)
  rcases hy.eq_or_lt with hy|hy
  · have := le_antisymm (hb'.trans_eq hy.symm) hb
    rw [this]
    simpa using add_nonneg (add_nonneg (mul_nonneg ha hc) hs) hr
  apply le_of_mul_le_mul_left _ (mul_pos hx hy)
  linarith only [sq_nonneg (a*y-b*x),mul_le_mul_of_nonneg_left he (mul_nonneg ha hy.le),
    mul_le_mul_of_nonneg_left hf (mul_nonneg hb hx.le),
    mul_le_mul_of_nonneg_right ha' (mul_nonneg hy.le hs),
    mul_le_mul_of_nonneg_right hb' (mul_nonneg hx.le hr)]

def fault (m : Table X) (σ τ : Config X) := rad m σ * rad m τ * ang m σ τ

theorem fault_nn (m : Table X) (σ τ) : 0 ≤ fault m σ τ :=
  mul_nonneg (mul_nonneg (rad_nn ..) (rad_nn ..)) (sqrt_nonneg _)

theorem two_columns (v : ι → Wave X) (i j) (σ τ : Config X) :
    2*(‖v i σ‖*‖v j τ‖) ≤ ‖v i σ‖*‖v i τ‖ + fault (family v) σ τ +
      (‖v j τ‖*‖v j σ‖ + fault (family v) τ σ) :=
  pairwise (rad_nn ..) (rad_nn ..) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    (norm_nonneg _) (rad_col ..) (rad_col ..) (fault_nn ..) (fault_nn ..)
    (rad_diff ..) (rad_diff ..)

end XY.Square.Selection
