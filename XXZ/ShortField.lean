module

public import XXZ.EnergyCross

/-!
# One-step quadratic support for the ground energy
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

theorem gap_remove (hg : Base t K μ f E φ) (a : ℂ) (w : Wave (Site L)) :
    (ev (a • φ + w) (gap t K μ f E)).re = (ev w (gap t K μ f E)).re := by
  rw [expand (gap_h ..),ev_scale,hg.ev_zero,smul_zero,Complex.zero_re,zero_add,mulVec_smul,
    hg.zero,smul_zero,zero_br,Complex.zero_re,mul_zero,add_zero]

theorem drift {a : ℂ} (hu : mass φ = 1) {w : Wave (Site L)}
    (hu' : (‖a‖:ℝ)^2 + mass w = 1) (u : Site L → ℝ)
    (hs : 2*|s| * (∑ i, |u i|) ≤ h) :
    s * ((‖a‖:ℝ)^2 * (ev φ (field u)).re + (ev w (field u)).re - (ev φ (field u)).re) ≤
    h * mass w := by
  have hn := mass_nonneg w
  have he := field_le u φ
  rw [hu,mul_one] at he
  rw [show (‖a‖:ℝ)^2 = 1 - mass w by linarith only [hu']]
  calc
    _ = s * ((ev w (field u)).re - mass w * (ev φ (field u)).re) := by ring
    _ ≤ |s| * ((∑ i, |u i|) * mass w + mass w * (∑ i, |u i|)) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply (abs_sub ..).trans
      rw [abs_mul,abs_of_nonneg hn]
      exact add_le_add (field_le u w) (mul_le_mul_of_nonneg_left he hn)
    _ = (2*|s| * (∑ i, |u i|)) * mass w := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hs hn

theorem Base.short (hg : Base t K μ f E φ) (ht : 0 ≤ t) (hk : |K| ≤ 2*t)
    (hh : 0 < h) (hf : ∀ i, h ≤ f i) (hr : Plain φ) (u : Site L → ℝ)
    (hs : 2*|s| * (∑ i, |u i|) ≤ h) (hu : mass ψ = 1) :
    s*((ev ψ (field u)).re - (ev φ (field u)).re) ≤
      (ev ψ (gap t K μ f E)).re + s^2 * (2*(∑ i, (u i)^2)/h) := by
  obtain ⟨a,w,he,hw,ha⟩ := perpendicular hg.unit ψ
  rw [hu] at ha
  have h1 := hg.separation ht hk hh hf w
  rw [hw,norm_zero,zero_pow (by decide : 2 ≠ 0),sub_zero] at h1
  have h2 := hg.cross ht hk hh hf hw (field u *ᵥ φ) a s
  have h3 : 2*s^2*‖a‖^2 * susc (gap_h t K μ f E) (field u *ᵥ φ) ≤
      s^2 * (2*(∑ i, (u i)^2)/h) := by
    rw [← mul_div_assoc,le_div_iff₀ hh,mul_assoc]
    have hb := hg.susc_le ht hk hh hf hr u
    calc
      _ = 2*s^2*‖a‖^2 * (h*susc (gap_h t K μ f E) (field u *ᵥ φ)) := by ring
      _ ≤ 2*s^2*1 * (∑ i, (u i)^2) := by
        have hp : ‖a‖^2 ≤ 1 := by linarith [mass_nonneg w]
        exact mul_le_mul (by gcongr) hb (mul_nonneg hh.le
          (sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hg.nonneg i))) (by positivity)
      _ = _ := by ring
  have h4 := drift (a := a) hg.unit ha.symm u hs
  rw [he,expand (field_h u),ev_scale,Complex.real_smul,Complex.re_ofReal_mul,mulVec_smul,
    gap_remove hg]
  linarith only [h1,h2,h3,h4]

theorem Base.step (hg : Base t K μ f E φ) (ht : 0 ≤ t) (hk : |K| ≤ 2*t)
    (hh : 0 < h) (hf : ∀ i, h ≤ f i) (hr : Plain φ) (u : Site L → ℝ)
    (hs : 2*|s| * (∑ i, |u i|) ≤ h) {E' : ℝ} (hp : Base t K μ g E' ψ)
    (he : ∀ i, g i = f i + s*u i) :
    E - s*(ev φ (field u)).re - s^2*(2*(∑ i, (u i)^2)/h) ≤ E' := by
  have hh' := hg.short ht hk hh hf hr u hs hp.unit
  have hp' := congrArg Complex.re hp.ev_zero
  simp only [gap_energy,hp.unit,mul_one,he,add_mul,mul_assoc,sum_add_distrib,
    ← mul_sum,Complex.zero_re,field_value] at hp' hh'
  rw [field_value]
  linarith only [hp',hh']

end XY.Square.Profile
