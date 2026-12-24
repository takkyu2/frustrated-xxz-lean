module

public import XXZ.Susceptibility

/-!
# Control of the cross term by the reduced resolvent
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Profile

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {L : ℕ}
variable {t K μ E β h r s : ℝ} {f g u : Site L → ℝ}
variable {φ ψ : Wave (Site L)}


open Upper

theorem scalar_cross {d : ℝ} (hd : 0 < d) (a b : ℝ) :
    2 * (a*b) ≤ b^2*d/2 + 2*(a^2/d) := by
  field_simp
  nlinarith [sq_nonneg (b*d-2*a)]

theorem Base.cross (hg : Base t K μ f E φ) (ht : 0 ≤ t) (hk : |K| ≤ 2*t)
    (hh : 0 < h) (hf : ∀ i, h ≤ f i) {w : Wave (Site L)} (hw : br φ w = 0)
    (u : Wave (Site L)) (a : ℂ) (s : ℝ) :
    2*s * (br (a • u) w).re ≤ (ev w (gap t K μ f E)).re/2 +
      2*s^2*‖a‖^2 * susc (gap_h t K μ f E) u := by
  let H := gap_h t K μ f E
  obtain ⟨i,_,hi⟩ := hg.gap_mode ht hk hh.le hf
  have hz : br (mode H i) w = 0 := by
    apply norm_eq_zero.mp
    rw [← hg.overlap hh hi,hw,norm_zero]
  rw [br_modes H,Complex.re_sum,mul_sum,cost_modes H,sum_div,susc,mul_sum,
    ← sum_add_distrib]
  apply sum_le_sum
  intro j _
  by_cases he : j = i
  · rw [he,hz]
    have hp : 0 ≤ H.eigenvalues i := hg.nonneg i
    simp only [norm_zero,mul_zero,Complex.zero_re,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,zero_mul,zero_div,zero_add]
    exact mul_nonneg (by positivity) (div_nonneg (sq_nonneg _) hp)
  have hd : 0 < H.eigenvalues j := lt_of_lt_of_le (by positivity) (hi _ he)
  rw [br_smul]
  calc
    _ ≤ |2*s| * ‖conj (a * br (mode H j) u) * br (mode H j) w‖ := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (abs_nonneg _)
    _ = 2 * ((|s| * ‖a‖ * ‖br (mode H j) u‖) * ‖br (mode H j) w‖) := by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),norm_mul,RCLike.norm_conj,norm_mul]
      ring
    _ ≤ _ := by
      apply (scalar_cross hd _ _).trans_eq
      rw [mul_pow,mul_pow,sq_abs]
      ring

theorem expand {A : Op X} (ha : A.IsHermitian) (u v : Wave X) :
    (ev (u+v) A).re =
      (ev u A).re + (ev v A).re + 2*(br (A *ᵥ u) v).re := by
  rw [← br_ev,mulVec_add,add_br,br_add,br_add,br_ev,br_ev,
    Complex.add_re,Complex.add_re,Complex.add_re,br_symm ha u v,br_re_flip (A *ᵥ u)]
  ring

theorem perpendicular {φ : Wave X} (hu : mass φ = 1) (v : Wave X) :
    ∃ (a : ℂ) (w : Wave X), v = a • φ + w ∧ br φ w = 0 ∧ mass v = ‖a‖^2 + mass w := by
  let a := br φ v
  let w := v - a • φ
  have hw : br φ w = 0 := by simp [w,br_sub,br_smul,br_self,hu,a]
  have he : v = a • φ + w := (add_sub_cancel ..).symm
  refine ⟨a,w,he,hw,?_⟩
  have hb := expand (isHermitian_one (n := Config X) (α := ℂ)) (a • φ) w
  rw [← he,one_mulVec,smul_br,hw,mul_zero,Complex.zero_re,mul_zero,add_zero,
    ev_one,ev_one,ev_one,mass_smul,hu,mul_one] at hb
  exact hb

theorem x_le (v : Wave X) (i : X) : |(ev v (pauliX i)).re| ≤ mass v := by
  have he := ev_square v (pauliX i)
  rw [x_adj,x_square,ev_one] at he
  have hh : mass (pauliX i *ᵥ v) = mass v := by exact_mod_cast he.symm
  exact (Complex.abs_re_le_norm _).trans ((ev_bound ..).trans (by rw [hh]; linarith))

theorem field_le (u : X → ℝ) (v : Wave X) :
    |(ev v (field u)).re| ≤ (∑ i, |u i|) * mass v := by
  rw [field_value,sum_mul]
  refine (abs_sum_le_sum_abs ..).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (x_le ..) (abs_nonneg _)

end XY.Square.Profile
