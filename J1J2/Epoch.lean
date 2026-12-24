module

public import J1J2.Tangent

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace TorusFee

variable {L n : ℕ} {x y r g K : ℝ} {p : Site L} {ω : State}

open Sharp

variable {W D : ℝ → ℝ → ℝ} {b C t P : ℝ} {f : Cell → ℝ} {F : Finset Cell}

def read (W : ℝ → ℝ → ℝ) (f : Cell → ℝ) (L : ℕ) :=
  (∑ p : Site L, W (gamma p) (nu p) * fejer f p) / volume L

def removed (n : ℕ) (W : ℝ → ℝ → ℝ) (f : Cell → ℝ) (L : ℕ) :=
  (∑ p : Site L, (W (gamma p) (nu p)*retain n (gamma p)) * fejer f p) / volume L

def integral (n L : ℕ) (W D : ℝ → ℝ → ℝ) (ω : State) (K g r : ℝ) :=
  (∑ p : Site L, W (gamma p) (nu p) * (poly (2*n) (gamma p) *
    (radial ω K g (gamma p) (nu p)+r^2*D (gamma p) (nu p)))) / volume L

def error (ω : State) (K g : ℝ) (L : ℕ) :=
  (∑ p : Site L, uncertainty ω K g p)/volume L

theorem integrated (n L : ℕ) (hW : Weight W) (hd : Price g b D)
    (hk : 0 ≤ K) (hg : 0 ≤ g) (hu : g < 1/2) (hr : 0 ≤ r)
    (hw : Minimizer (1/2) K g ω) :
    4*r*removed n W (transverseKernel ω) L ≤
      integral n L W D ω K g r + loss n r b * error ω K g L := by
  have h0 := (hd (0 : Site L)).1.trans (hd (0 : Site L)).2.1
  have h1 : 0 ≤ loss n r b := by unfold loss slack cap; positivity
  let f := transverseKernel ω
  have ha (p : Site L) : 4*r*((W (gamma p) (nu p)*retain n (gamma p))*intensity f p) ≤
      W (gamma p) (nu p) * (poly (2*n) (gamma p) *
        (radial ω K g (gamma p) (nu p)+r^2*D (gamma p) (nu p))) +
      loss n r b * uncertainty ω K g p := by
    have hp := mul_le_mul_of_nonneg_left (charged hd hk hg hu hr hw p n) (hW p).1
    rw [mul_add] at hp
    exact le_trans (by unfold f; convert hp using 1; ring)
      (add_le_add le_rfl (mul_le_of_le_one_left
        (mul_nonneg h1 (uncertainty_nonneg ω K hg p)) (hW p).2))
  have hh := div_le_div_of_nonneg_right
    (sum_le_sum (s:=univ) fun p _ => ha p) (volume_pos L).le
  rw [← mul_sum,sum_add_distrib,← mul_sum,add_div] at hh
  have he := weighted_sum (fejer f (L:=L)) (fun x y => W x y*retain n x)
  unfold intensity at hh
  rw [he] at hh
  unfold removed integral error
  simpa only [f,mul_div_assoc] using hh

theorem retained_lower (n L : ℕ) (he : ∀ x, f (-x) = f x) (hp : Positive f)
    (hW : Weight W) (hc : 0 ≤ C)
    (hw : ∀ {j} (p : Site j), 1-Momentum.test F p ≤ C * (1-gamma p)) :
    read W f L - Gram.square (localAverage L f) F -
      C/((↑(2*n):ℝ)+1)*localAverage L f 0 ≤ removed n W f L := by
  let d := C/((↑(2*n):ℝ)+1)
  have hh (p : Site L) :
      W (gamma p) (nu p) * fejer f p - Momentum.test F p * fejer f p -
      d * fejer f p ≤ (W (gamma p) (nu p)*retain n (gamma p))*fejer f p := by
    have hu : W (gamma p) (nu p)*max 0 (gamma p) ^ (2*n+1) ≤ Momentum.test F p + d := by
      rcases le_total (gamma p) 0 with hx|hx
      · rw [max_eq_left hx,zero_pow (by omega : 2*n+1 ≠ 0),mul_zero]
        exact add_nonneg (test_nonneg F p) (by unfold d; positivity)
      rw [max_eq_right hx]
      apply (mul_le_of_le_one_left (pow_nonneg hx _) (hW p).2).trans
      exact sub_le_iff_le_add'.mp (mode_lower (gamma_hi p) (even_two_mul n) hc
        (test_nonneg F p) (hw p))
    unfold retain
    linarith only [mul_le_mul_of_nonneg_right hu (fejer_pos hp p)]
  have ho : ∑ p : Site L, fejer f p = volume L * localAverage L f 0 := by
    simpa only [pow_zero,one_mul,walk] using spectral_origin he L 0
  have ht := div_le_div_of_nonneg_right (sum_le_sum (s:=univ) fun p _ => hh p) (volume_pos L).le
  rw [sum_sub_distrib,sum_sub_distrib,spectral_window he,← mul_sum,ho,
    mul_left_comm d,sub_div,sub_div,mul_div_cancel_left₀ _ (volume_pos L).ne',
    mul_div_cancel_left₀ _ (volume_pos L).ne'] at ht
  exact ht

end TorusFee
end FrustratedXXZ
