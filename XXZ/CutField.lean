module

public import XXZ.Segments

/-!
# Removing the lower cutoff on transverse field perturbations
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

theorem Base.quadratic (hg : Base t K μ f E φ) (ht : 0 ≤ t) (hk : |K| ≤ 2*t)
    (hh : 0 < h) (hf : ∀ i, h ≤ f i) (hr : Plain φ) (u : Site L → ℝ)
    (he : ∀ i, h ≤ f i + u i) (w : Wave (Site L)) :
    (∑ i, u i * ((ev w (pauliX i)).re - (ev φ (pauliX i)).re * mass w)) ≤
     (ev w (gap t K μ f E)).re + (2*(∑ i, (u i)^2)/h) * mass w := by
  obtain ⟨E',ψ,hp⟩ := base_exists t K μ (fun i => f i + u i)
  have hs := mul_le_mul_of_nonneg_right (hg.segment ht hk hh hf hr u he hp) (mass_nonneg w)
  have hw := hp.lower w
  rw [gap_energy] at hw ⊢
  rw [field_value] at hs
  simp only [add_mul,mul_sub,sum_sub_distrib,sum_add_distrib,← mul_assoc,← sum_mul] at hw hs ⊢
  linarith only [hw,hs]

def clip (x : ℝ) := max x (-(1/2))

theorem clipped (x : ℝ) : clip x ^ 2 ≤ x^2 ∧ |x - clip x| ≤ 2*x^2 := by
  unfold clip
  rcases le_total (-(1/2:ℝ)) x with h|h
  · rw [max_eq_left h,sub_self,abs_zero]
    exact ⟨le_rfl,by positivity⟩
  rw [max_eq_right h,abs_of_nonpos (sub_nonpos.mpr h)]
  constructor <;> nlinarith

theorem Base.absolute (hg : Base t K μ (fun _ => h) E φ) (ht : 0 ≤ t) (hk : |K| ≤ 2*t)
    (hh : 0 < h) (hr : Plain φ) (u : Site L → ℝ) (w : Wave (Site L)) :
    h * (∑ i, u i * ((ev w (pauliX i)).re - (ev φ (pauliX i)).re * mass w)) ≤
     (ev w (gap t K μ (fun _ => h) E)).re + 8*h*(∑ i, (u i)^2)*mass w := by
  let z := fun i => (ev w (pauliX i)).re - (ev φ (pauliX i)).re * mass w
  have hw := mass_nonneg w
  have hz (i) : |z i| ≤ 2*mass w := by
    have hi := x_le φ i
    rw [hg.unit] at hi
    apply (abs_sub ..).trans
    rw [abs_mul,abs_of_nonneg hw,two_mul]
    exact add_le_add (x_le ..) (mul_le_of_le_one_left hw hi)
  have h1 (i) : h * (u i * z i) ≤ h*clip (u i)*z i + 4*h*(u i)^2*mass w := by
    have he : (u i-clip (u i))*z i ≤ 2*(u i)^2 * (2*mass w) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      exact mul_le_mul (clipped _).2 (hz i) (abs_nonneg _) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left he hh.le]
  have h2 : 2*(∑ i, (h * clip (u i))^2)/(h/2) ≤ 4*h*(∑ i, (u i)^2) := by
    simp only [mul_pow,← mul_sum]
    apply le_trans (b := 4*h*(∑ i, clip (u i)^2))
    · apply le_of_eq; field_simp; ring
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => (clipped _).1) (by positivity)
  have h3 := hg.quadratic ht hk (half_pos hh) (fun i => by linarith) hr
    (fun i => h * clip (u i)) (fun i => by
      have ha : -(1/2) ≤ clip (u i) := le_max_right ..
      linarith only [mul_le_mul_of_nonneg_left ha hh.le]) w
  rw [mul_sum]
  refine (sum_le_sum (fun i _ => h1 i)).trans ?_
  rw [sum_add_distrib,← sum_mul,← mul_sum]
  unfold z
  linarith only [h3,mul_le_mul_of_nonneg_right h2 hw]

end XY.Square.Profile
