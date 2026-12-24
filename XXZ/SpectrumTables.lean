module

public import XXZ.SpectrumMeans

/-!
# Assembling the two half-interval certificates and the analytic moments
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Momentum.Spectrum

open Finset Matrix Instrument Pulse.Axis

variable {L n j : ℕ} {t K r s a b A B C D J x y z d : ℝ}
  {m : ℤ} {ψ : Wave (Site L)} {q : Bool} {p : Site L} {ω : State}

def table (l a b c : ℝ) (z : ℤ) (p q : Row) : Trial :=
  ⟨l,a,b,c,joined z p q,(z+measure 1 p+measure 1 q)/100000000,
    (measure 2 p-measure 2 q)/100000000⟩

theorem table_fit {l c : ℝ} {z : ℤ} {u v : Row} {k : Bool}
    (hj : 1 ≤ j) (hl : 0 < l)
    (hp : ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 → (evaluate x (z::u)/100000000)^2 ≤
      l*(a - b*x - c*x^2 + (if q=k then x^j else 0)))
    (hn : ∀ {x : ℝ}, 0 ≤ x → x ≤ 1 → (evaluate x (z::v)/100000000)^2 ≤
      l*(a + b*x - c*x^2)) :
    Fits (table l a b c z u v) q k j := by
  refine ⟨hl,?_,joined_zero z u v,joined_one z u v⟩
  intro x hx hy
  rcases le_total 0 x with h|h
  · simpa only [table,joined,side,Bool.false_eq_true,ite_false,ite_true,max_eq_right h,
      max_eq_left (neg_nonpos.mpr h),zero_mul,add_zero,loadOf,evaluate] using hp h hy
  have he := hn (neg_nonneg.mpr h) (by linarith)
  simp only [table,joined,side,Bool.false_eq_true,ite_false,ite_true,max_eq_left h,
    max_eq_right (neg_nonneg.mpr h),zero_mul,add_zero,loadOf,zero_pow (by omega : j ≠ 0),
    ite_self]
  simpa only [evaluate,mul_neg,neg_sq,sub_eq_add_neg] using he

open Real

theorem bounds_pi : 9.869604401089358618 < π^2 ∧ π^2 < 9.869604401089358619 := by
  constructor <;> nlinarith only [pi_gt_d20,pi_lt_d20,pi_pos]

set_option maxHeartbeats 1000000 in
theorem moments :
    wallis 2 = (1:ℝ) / 2 * wallis 0 ∧
    wallis 3 = (2:ℝ) / 3 * wallis 1 ∧
    wallis 4 = (3:ℝ) / 4 * wallis 2 ∧
    wallis 5 = (4:ℝ) / 5 * wallis 3 ∧
    wallis 6 = (5:ℝ) / 6 * wallis 4 ∧
    wallis 7 = (6:ℝ) / 7 * wallis 5 ∧
    wallis 8 = (7:ℝ) / 8 * wallis 6 ∧
    wallis 9 = (8:ℝ) / 9 * wallis 7 ∧
    wallis 10 = (9:ℝ) / 10 * wallis 8 ∧
    wallis 11 = (10:ℝ) / 11 * wallis 9 ∧
    wallis 12 = (11:ℝ) / 12 * wallis 10 ∧
    wallis 13 = (12:ℝ) / 13 * wallis 11 := by
  refine ⟨?_,?_⟩
  · have h := wallis_recur 0; norm_num at h ⊢; exact h
  refine ⟨?_,?_⟩
  · have h := wallis_recur 1; norm_num at h ⊢; exact h
  refine ⟨?_,?_⟩
  · have h := wallis_recur 2; norm_num at h ⊢; exact h
  refine ⟨?_,?_⟩
  · have h := wallis_recur 3; norm_num at h ⊢; exact h
  refine ⟨?_,?_⟩
  · have h := wallis_recur 4; norm_num at h ⊢; exact h
  refine ⟨?_,?_⟩
  · have h := wallis_recur 5; norm_num at h ⊢; exact h
  refine ⟨?_,?_⟩
  · have h := wallis_recur 6; norm_num at h ⊢; exact h
  refine ⟨?_,?_⟩
  · have h := wallis_recur 7; norm_num at h ⊢; exact h
  refine ⟨?_,?_⟩
  · have h := wallis_recur 8; norm_num at h ⊢; exact h
  refine ⟨?_,?_⟩
  · have h := wallis_recur 9; norm_num at h ⊢; exact h
  refine ⟨?_,?_⟩
  · have h := wallis_recur 10; norm_num at h ⊢; exact h
  have h := wallis_recur 11; norm_num at h ⊢; exact h

end XY.Square.Momentum.Spectrum
