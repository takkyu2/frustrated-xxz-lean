module

public import J1J2.PolarLimit

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace TorusFee

open Sharp

variable {L : ℕ} {ω : State} {K g b a d f x y w t R : ℝ} {U V W D : ℝ → ℝ → ℝ}

open Moment

variable {Q T : ℝ → ℝ → ℝ} {z A v q m a' : ℝ}

/-- At the zero mode Lean's totalized division returns zero, which is allowed by Price. -/
def quotientRate (g x y : ℝ) := (1-x) / stiffness g x y

theorem quotient_price (hg : 0 ≤ g) (hu : g < 1/2) :
    Price g (1/(1-2*g)) (quotientRate g) := by
  intro L p
  have hh : 0 < 1-2*g := by linarith
  rcases (gamma_hi p).eq_or_lt with hp|hp
  · simp only [hp,quotientRate,sub_self,zero_div,mul_zero,le_refl,true_and,and_true]
    positivity
  have hx := sub_pos.mpr hp
  have hs := stiff_lower hg p
  have h := (mul_pos hh hx).trans_le hs
  unfold quotientRate
  refine ⟨div_nonneg hx.le h.le, (div_le_div_iff₀ h hh).mpr ?_,?_⟩
  · rw [one_mul,mul_comm]
    exact hs
  rw [mul_div_cancel₀ _ h.ne']

theorem residual_nonneg (hv : 0 ≤ v) (hq : 0 ≤ q) (ht : t^2 ≤ v*q) (m : ℝ) :
    0 ≤ v-2*m*t+m^2*q := by
  rcases hq.eq_or_lt with he|he
  · subst q
    have ht' : t = 0 := by nlinarith only [ht]
    simpa only [ht',mul_zero,sub_zero,add_zero] using hv
  apply nonneg_of_mul_nonneg_right _ he
  nlinarith only [ht,sq_nonneg (t-m*q)]

def rebate (T Q : ℝ → ℝ → ℝ) (x y : ℝ) :=
  (1-2*x+y)*(2*T x y-(1-x)*Q x y)

def quadratic (Q : ℝ → ℝ → ℝ) (x y : ℝ) :=
  (1-2*x+y)*(1-y)*Q x y

def corrected (g : ℝ) (V T Q : ℝ → ℝ → ℝ) (x y : ℝ) :=
  (V x y-g*rebate T Q x y-g^2*quadratic Q x y)/(1-2*g)

theorem correction_eq (g x y : ℝ) (V T Q : ℝ → ℝ → ℝ) :
    stiffness g x y * (V x y-g*rebate T Q x y-g^2*quadratic Q x y) -
      (1-2*g)*(V x y*(1-x)) =
    g*(1-2*x+y)*(V x y-2*stiffness g x y*T x y+(stiffness g x y)^2*Q x y) := by
  unfold rebate quadratic stiffness
  ring

theorem Pairing.correction (h : Pairing V Q T a') (hg : 0 ≤ g) (hu : g < 1/2) (p : Site L) :
    V (gamma p) (nu p)*quotientRate g (gamma p) (nu p) ≤
    corrected g V T Q (gamma p) (nu p) := by
  have hh : 0 < 1-2*g := by linarith
  have hv := (h.left p).1
  have hd := residual_nonneg hv (h.right p).1 (h.det p) (stiffness g (gamma p) (nu p))
  have he : 0 ≤ 1-2*gamma p+nu p := by linarith only [(nu_bounds p).1]
  unfold corrected quotientRate
  rcases (gamma_hi p).eq_or_lt with hp|hp
  · have hy : nu p = 1 := by
      nlinarith only [hp,(nu_bounds p).1,(nu_bounds p).2]
    unfold rebate quadratic
    rw [hp,hy] at hv ⊢
    norm_num
    exact div_nonneg hv hh.le
  have hs := (mul_pos hh (sub_pos.mpr hp)).trans_le (stiff_lower hg p)
  rw [← mul_div_assoc,div_le_div_iff₀ hs hh,mul_comm _ (1-2*g),mul_comm _ (stiffness _ _ _)]
  apply sub_nonneg.mp
  rw [correction_eq]
  exact mul_nonneg (mul_nonneg hg he) hd

theorem Pairing.covers (h : Pairing V Q T a') (hg : 0 ≤ g) (hu : g < 1/2) :
    Covers (fun x y => U x y * radial ω K g x y + corrected g V T Q x y)
      (fee U V (quotientRate g) ω K g) :=
  fun p => add_le_add le_rfl (h.correction hg hu p)

end TorusFee
end FrustratedXXZ
