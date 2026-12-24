module

public import J1J2.ModeSymmetry

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

variable {L n : ℕ} {t K g r A B : ℝ} {ω : State} {p : Site L}

def radial (ω : State) (K g x y : ℝ) :=
  shell ω (1/2) K step x + g * shell ω (-(1/2)) K diagStep y

def Majorant (ω : State) (K g A B : ℝ) :=
  ∀ x y, 0 ≤ x → x ≤ 1 → 2*x-1 ≤ y → y ≤ x^2 →
    radial ω K g x y ≤ (1-2*g)*(A+B*x)

theorem radial_sum (ω : State) (K g : ℝ) (L : ℕ) (w : ℝ → ℝ) :
    ∑ p : Site L, oscillator ω K g p * w (gamma p) =
    ∑ p : Site L, radial ω K g (gamma p) (nu p)/(1-2*g) * w (gamma p) := by
  simp only [oscillator,radial,div_mul_eq_mul_div,← sum_div,add_mul,mul_assoc g,
    sum_add_distrib,← mul_sum]
  rw [band_sum L ω _ _ step gamma w (step_sum L w),
    band_sum L ω _ _ diagStep nu w (diag_sum L w)]
  simp only [mul_assoc (4:ℝ),← mul_sum]
  simp only [div_eq_mul_inv,_root_.mul_inv_rev]
  ring

theorem Majorant.budget (h : Majorant ω K g A B) (hk : 0 ≤ K) (hg : 0 ≤ g) (hu : g < 1/2)
    (hw : Minimizer (1/2) K g ω) : Budget (transverseKernel ω) A B := by
  refine momentum_budget hk hg hu hw fun L n => ?_
  rw [radial_sum,avg,avg,← mul_div_assoc,← mul_div_assoc,← add_div,mul_sum,mul_sum,
    ← sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (volume_pos L).le
  refine sum_le_sum fun p _ => ?_
  rcases le_total (gamma p) 0 with hp|hp
  · simp [Momentum.charge,max_eq_left hp]
  have he := (div_le_iff₀ (by linarith : 0 < 1-2*g)).mpr
    ((h _ _ hp (gamma_hi p) (nu_bounds p).1 (nu_bounds p).2).trans_eq (mul_comm _ _))
  simp only [Momentum.charge,max_eq_right hp,pow_one]
  exact (mul_le_mul_of_nonneg_right he (mul_nonneg hp (factor_nonneg n (gamma p)))).trans_eq (by ring)

theorem Majorant.atom (h : Majorant ω K g A B) (hk : 0 ≤ K) (hg : 0 ≤ g) (hu : g < 1/2)
    (hw : Minimizer (1/2) K g ω) (hr : 0 < r) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    near (transverseKernel ω) - ((r^2+A)*0.489 + B*0.373)/(4*r) ≤ bx ω :=
  (h.budget hk hg hu hw).order (kernel_pos false hw.1) (kernel_le false hw.1) hr le_rfl le_rfl ha hb

end FrustratedXXZ
