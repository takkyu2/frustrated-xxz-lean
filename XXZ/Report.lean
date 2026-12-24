module

public import XXZ.Readout

/-!
# Simultaneous readout of the real correlations of a finite family of vectors
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Selection

open Switch XY.Square.Dynamic Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

open Real Coins
variable {X κ : Type} [Fintype X] [Fintype κ]
variable {v : Option κ → Wave X} {n : ℕ}


def signal (v : Option κ → Wave X) (σ : Config X) (j : κ) :=
  mark v none (some j) σ

def report (n : ℕ) (v : Option κ → Wave X) (α : Outcome κ n) : Wave X :=
  fun σ => (↑(rad (family v) σ * amp (signal v σ) α) : ℂ)

theorem signal_bound (v : Option κ → Wave X) (σ) (j) : |signal v σ j| ≤ 1 :=
  mark_le ..

theorem report_sq (v : Option κ → Wave X) (α : Outcome κ n) (σ) :
    ‖report n v α σ‖^2 = rad (family v) σ ^ 2 * amp (signal v σ) α ^ 2 := by
  rw [report,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow]

theorem report_diag (n : ℕ) (v : Option κ → Wave X) :
    Diag.prob (family (report n v)) = Diag.prob (family v) := by
  ext σ
  rw [Diag.prob_family]
  simp only [report_sq,← mul_sum,amp_one (signal_bound v σ),mul_one]
  rw [Diag.prob_family,rad,Diag.prob_family,sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]

theorem report_unit (n : ℕ) (hv : ∑ j, mass (v j) = 1) :
    ∑ α, mass (report n v α) = 1 := by
  have he := Diag.mass_one (normalized hv)
  rw [← report_diag n] at he
  simp only [Diag.prob_family] at he
  unfold mass
  rw [sum_comm]
  exact he

theorem signal_cost (v : Option κ → Wave X) (σ) (j) :
    (rad (family v) σ)^2 * (signal v σ j)^2 ≤ ‖v (some j) σ‖^2 := by
  rw [signal,mark,mul_pow,mul_left_comm,← mul_pow,coord_val]
  have hl := coord_le v none σ
  rw [← sq_le_one_iff_abs_le_one] at hl
  apply (mul_le_of_le_one_left (sq_nonneg _) hl).trans
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2

theorem report_cost (hv : ∑ j, mass (v j) = 1) (hn : 0 < n) (j : κ) :
    ∑ α : Outcome κ n, (out (α j))^2 * mass (report n v α) ≤ mass (v (some j)) + 4/n := by
  simp only [mass,mul_sum]
  rw [sum_comm]
  have he : 4/(n:ℝ) = ∑ σ, (rad (family v) σ)^2 * (4/n) := by
    rw [← sum_mul,rad_sum (normalized hv),one_mul]
  rw [he,← sum_add_distrib]
  apply sum_le_sum
  intro σ _
  simp only [report_sq,mul_comm ((out _)^2),mul_assoc,← mul_sum]
  apply (mul_le_mul_of_nonneg_left (amp_moment (signal_bound v σ) hn j) (sq_nonneg _)).trans
  rw [mul_add]
  exact add_le_add (signal_cost ..) le_rfl

theorem report_coeff (v : Option κ → Wave X) (α : Outcome κ n) (σ τ) :
    (conj (report n v α σ) * report n v α τ).re =
      Switch.affinityAt (Diag.prob (family v)) σ τ *
        amp (signal v σ) α * amp (signal v τ) α := by
  rw [report,report,Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_re]
  change _ = rad (family v) σ * rad (family v) τ * _ * _
  ring

def chargeRead (κ : Type) [Fintype κ] (n : ℕ) (F : Outcome κ n → ℝ) :=
  (Fintype.card κ:ℝ) * n * 2 * ∑ α, |F α|

theorem report_error (v : Option κ → Wave X) (F : Outcome κ n → ℝ) (σ τ) :
    |(∑ α, F α * (conj (report n v α σ) * report n v α τ).re) -
      Switch.affinityAt (Diag.prob (family v)) σ τ * ∑ α, (amp (signal v σ) α)^2 * F α| ≤
      chargeRead κ n F * fault (family v) σ τ := by
  let w := Switch.affinityAt (Diag.prob (family v)) σ τ
  have hw : 0 ≤ w := mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  rw [mul_sum,← sum_sub_distrib,chargeRead,mul_sum,sum_mul]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro α _
  have he := amp_close (signal_bound v σ) (signal_bound v τ) hw
    (fun j => mark_close v none (some j) σ τ) α
  rw [report_coeff]
  let p := amp (signal v σ) α
  let q := amp (signal v τ) α
  change |F α * (w*p*q)-w*(p^2*F α)| ≤ _
  rw [show F α * (w*p*q)-w*(p^2*F α) = F α * (p*(w*(q-p))) by ring,
    abs_mul,abs_mul,abs_mul,abs_of_nonneg hw,abs_sub_comm]
  apply (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left
    (mul_nonneg hw (abs_nonneg _)) (amp_le (signal_bound v σ) α)) (abs_nonneg _)).trans
  exact (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans_eq (by ring)


end XY.Square.Selection
