module

public import J1J2.PolarMode

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace TorusFee

open Sharp

variable {L : ℕ} {ω : State} {K g b a d f x y w t R : ℝ} {U V W D : ℝ → ℝ → ℝ}

variable {v : Cell → ℝ} {F : Finset Cell} {A C z : ℝ}

/-- Only an upper contact at the ordering momentum is needed. -/
structure Contact (W : ℝ → ℝ → ℝ) (z A : ℝ) : Prop where
  norm : 0 ≤ z
  slope : 0 ≤ A
  above : ∀ {L} (p : Site L), W (gamma p) (nu p) ≤ z + A*(1-gamma p)

theorem contact_cut (n : ℕ) (hx : x ≤ 1) (ht : 0 ≤ t)
    (hz : 0 ≤ z) (ha : 0 ≤ A) (hc : 0 ≤ C) (hw : w ≤ z + A*(1-x))
    (he : 1-t ≤ C*(1-x)) :
    w*max 0 x ^ (2*n+1) ≤ z*t + (z*C+A)/((↑(2*n):ℝ)+1) := by
  rcases le_total x 0 with hy|hy
  · rw [max_eq_left hy,zero_pow (by omega : 2*n+1 ≠ 0),mul_zero]
    positivity
  rw [max_eq_right hy]
  have ha' : (1-x)*x^(2*n+1) ≤ 1/((↑(2*n):ℝ)+1) := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hx)) (clip hy hx _)
    rw [pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hy _) hx
  have hs := mode_lower hx (even_two_mul n) hc ht he
  rw [add_div,mul_div_assoc, div_eq_mul_one_div A]
  linear_combination (x^(2*n+1))*hw + z*hs + A*ha'

theorem Contact.lower (h : Contact W z A) (n L : ℕ) (he : ∀ x, v (-x) = v x)
    (hp : Positive v) (hc : 0 ≤ C)
    (hw : ∀ {j} (p : Site j), 1-Momentum.test F p ≤ C * (1-gamma p)) :
    read W v L - z*Gram.square (localAverage L v) F -
      (z*C+A)/((↑(2*n):ℝ)+1)*localAverage L v 0 ≤ removed n W v L := by
  let d := (z*C+A)/((↑(2*n):ℝ)+1)
  have hh (p : Site L) :
      W (gamma p) (nu p) * fejer v p - z*(Momentum.test F p * fejer v p) -
      d * fejer v p ≤ (W (gamma p) (nu p)*retain n (gamma p))*fejer v p := by
    have hu := contact_cut n (gamma_hi p) (test_nonneg F p) h.norm h.slope hc (h.above p) (hw p)
    unfold retain d
    linarith only [mul_le_mul_of_nonneg_right hu (fejer_pos hp p)]
  have ho : ∑ p : Site L, fejer v p = volume L * localAverage L v 0 := by
    simpa only [pow_zero,one_mul,walk] using spectral_origin he L 0
  have ht := div_le_div_of_nonneg_right (sum_le_sum (s:=univ) fun p _ => hh p) (volume_pos L).le
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,spectral_window he,← mul_sum,ho,
    mul_left_comm d,mul_left_comm z,sub_div,sub_div,mul_div_cancel_left₀ _ (volume_pos L).ne',
    mul_div_cancel_left₀ _ (volume_pos L).ne'] at ht
  exact ht

def mixedIntegral (n L : ℕ) (U V D : ℝ → ℝ → ℝ) (ω : State) (K g : ℝ) :=
  (∑ p : Site L, poly (2*n) (gamma p) * fee U V D ω K g (gamma p) (nu p)) / volume L

theorem Pairing.integrate (h : Pairing U V W R) (n L : ℕ) (hd : Price g b D)
    (hk : 0 ≤ K) (hg : 0 ≤ g) (hu : g < 1/2)
    (hw : Minimizer (1/2) K g ω) :
    4*removed n W (transverseKernel ω) L ≤
      mixedIntegral n L U V D ω K g + R*loss n 1 b * error ω K g L := by
  have hh := div_le_div_of_nonneg_right
    (sum_le_sum (s:=univ) fun (p : Site L) _ => h.mode hd hk hg hu hw p n) (volume_pos L).le
  rw [← mul_sum,sum_add_distrib,← mul_sum,add_div] at hh
  have he := weighted_sum (fejer (transverseKernel ω) (L:=L)) (fun x y => W x y*retain n x)
  unfold intensity at hh
  rw [he] at hh
  unfold removed mixedIntegral error
  simpa only [mul_div_assoc] using hh

end TorusFee
end FrustratedXXZ
