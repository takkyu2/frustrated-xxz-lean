module

public import XXZ.CleanSource

/-!
# Energy and norm bounds for long imaginary-time translations
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Iso

variable {t K μ a b c v x C : ℝ} {ω η ξ : State}
  {V U : State → ℝ} {F : ℕ → State → ℝ}
  {A B : Spot} {d : Bool} {i j k : Cell}

open Selection Port

open Spectral
variable {z : ℂ} {D E : Spot}

variable {X : Type} [Fintype X] {q : Box t K μ} {s : Series t K μ η}
  {h δ : ℝ} {L : ℕ} {φ : Wave (Site L)}

variable {H : Op X}
open Upper

theorem resolve_mass (ha : H.IsHermitian) (f : Config X → ℝ) (u : Wave X) :
    mass (resolve ha (fun i => (f i:ℂ)) *ᵥ u) =
      ∑ i, ‖br (mode ha i) u‖^2 * (f i)^2 := by
  have he := congrArg Complex.re (ev_square u (resolve ha (fun i => (f i:ℂ))))
  rw [(resolve_real ha f).eq,resolve_mul,Complex.ofReal_re] at he
  rw [← he,← resolve_ev ha (fun i => (f i)^2)]
  simp only [Complex.ofReal_mul,pow_two]

theorem after_delay (ha : H.IsHermitian) (hn : ∀ i, 0 ≤ ha.eigenvalues i) (hx : 0 < x) :
    Upper.Small (kernel H x * H) (1/x) := by
  intro v
  rw [kernel,← Complex.ofReal_neg,resolve_exp ha]
  conv_lhs => arg 1; lhs; rhs; rw [← resolve_eq ha]
  rw [resolve_mul]
  simp_rw [← Complex.ofReal_mul]
  rw [resolve_mass ha,mass_modes ha,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_comm ((1/x)^2)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (hn _)) _ 2
  rw [mul_comm (Real.exp _),neg_mul,Real.exp_neg,le_div_iff₀' hx,← mul_assoc,← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _),one_mul]
  linarith only [Real.add_one_le_exp (x*ha.eigenvalues i)]

theorem before_delay (ha : H.IsHermitian) (hn : ∀ i, 0 ≤ ha.eigenvalues i)
    (hx : 0 ≤ x) (v : Wave X) :
    mass (v-kernel H x *ᵥ v) ≤ x * (ev v H).re := by
  rw [show v-kernel H x *ᵥ v = (1 - kernel H x) *ᵥ v by rw [sub_mulVec,one_mulVec],
    kernel,← Complex.ofReal_neg,resolve_exp ha]
  conv_lhs => rw [← resolve_one ha,resolve_sub]
  have he (i) : (1:ℂ) - Real.exp (-x * ha.eigenvalues i) =
      ((1 - Real.exp (-x * ha.eigenvalues i) : ℝ):ℂ) := by simp
  simp_rw [he]
  rw [resolve_mass ha,cost_modes ha,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_left_comm x]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hv := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hx) (hn i))
  have hp := Real.exp_pos (-x*ha.eigenvalues i)
  nlinarith only [Real.add_one_le_exp (-x*ha.eigenvalues i),mul_nonneg hp.le (sub_nonneg.mpr hv)]

theorem PureField.law (hq : PureField q) (hr : Zone t K) : Upper.Law q.v := by
  obtain ⟨E,_,hg⟩ := hq
  exact source_law hr.pos.le hr.bound q.field hg

theorem PureField.flow (hq : PureField q) (hr : Zone t K) (hx : 0 ≤ x) :
    Flow q.v (kernel q.H x) := by
  obtain ⟨E,he,hg⟩ := hq
  rw [he]
  exact source_flow hr.pos.le hr.bound hg hx

theorem PureField.after (hq : PureField q) (hx : 0 < x) :
    Upper.Small (kernel q.H x * q.H) (1/x) := by
  obtain ⟨E,he,hg⟩ := hq
  rw [he]
  exact after_delay (gap_hermitian ..) hg.nonneg hx

theorem PureField.before (hq : PureField q) (hx : 0 ≤ x) (v : Wave (Site q.L)) :
    mass (v-kernel q.H x *ᵥ v) ≤ x * (ev v q.H).re := by
  obtain ⟨E,he,hg⟩ := hq
  rw [he]
  exact before_delay (gap_hermitian ..) hg.nonneg hx v


end Iso

end XY.Square.Pulse
