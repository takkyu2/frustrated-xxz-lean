module

public import XXZ.SpinBasis

/-!
# Four-variable stability for the easy-plane bond, including both isotropic endpoints
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Disk

def rq (b c x y z w : ℝ) := x*y + z*w + b*(x*w+y*z) + c*(x*z+y*w)
def cq (b c : ℝ) (x y z w : ℂ) := x*y + z*w + b*(x*w+y*z) + c*(x*z+y*w)

theorem rq_nonpos {b c x y z w : ℝ} (h₁ : 1 ≤ b+c) (h₂ : b ≤ 1+c) (h₃ : c ≤ 1+b)
    (h : x+y+z+w = 0) : rq b c x y z w ≤ 0 := by
  have he : 8*rq b c x y z w = (1+b+c)*(x+y+z+w)^2 -
      (b+c-1)*(x+y-z-w)^2 - (1+c-b)*(x+w-y-z)^2 - (1+b-c)*(x+z-y-w)^2 := by
    unfold rq
    ring
  rw [h,zero_pow (by decide),mul_zero] at he
  linarith only [he,mul_nonneg (sub_nonneg.mpr h₁) (sq_nonneg (x+y-z-w)),
    mul_nonneg (sub_nonneg.mpr h₂) (sq_nonneg (x+w-y-z)),
    mul_nonneg (sub_nonneg.mpr h₃) (sq_nonneg (x+z-y-w))]

theorem upper_quad {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h₁ : 1 ≤ b+c) (h₂ : b ≤ 1+c) (h₃ : c ≤ 1+b)
    {x y z w : ℂ} (hx : 0 < x.im) (hy : 0 < y.im) (hz : 0 < z.im) (hw : 0 < w.im) :
    cq b c x y z w ≠ 0 := by
  intro he
  let l := (x.re+y.re+z.re+w.re)/(x.im+y.im+z.im+w.im)
  have hp : 0 < x.im+y.im+z.im+w.im := by positivity
  have hu : (x.re-l*x.im)+(y.re-l*y.im)+(z.re-l*z.im)+(w.re-l*w.im) = 0 := by
    have hm : l*(x.im+y.im+z.im+w.im) = x.re+y.re+z.re+w.re := div_mul_cancel₀ _ hp.ne'
    linarith only [hm]
  have hv : rq b c (x.re-l*x.im) (y.re-l*y.im) (z.re-l*z.im) (w.re-l*w.im) =
      (cq b c x y z w).re - l*(cq b c x y z w).im +
      (1+l^2)*rq b c x.im y.im z.im w.im := by
    simp only [rq,cq,Complex.add_re,Complex.mul_re,Complex.add_im,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im]
    ring
  rw [he,Complex.zero_re,Complex.zero_im,mul_zero,sub_zero,zero_add] at hv
  have hn := rq_nonpos h₁ h₂ h₃ hu
  rw [hv] at hn
  have hg : 0 < rq b c x.im y.im z.im w.im := by unfold rq; positivity
  exact hn.not_gt (by positivity)

theorem small_sq {x : ℂ} (h : ‖x‖ < 1) : x.re*x.re + x.im*x.im < 1 := by
  rw [← Complex.normSq_apply,← Complex.sq_norm]
  nlinarith [norm_nonneg x]

theorem left_nonzero {x : ℂ} (hx : ‖x‖ < 1) : L x false ≠ 0 := by
  change 1+x ≠ 0
  simpa using (linear_ne (a := 1) (b := 1) one_ne_zero le_rfl hx)

theorem right_nonzero {y : ℂ} (hy : ‖y‖ < 1) : R y true ≠ 0 := by
  change -Complex.I * (1-y) ≠ 0
  apply mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
  exact sub_ne_zero.mpr (fun h => (by simpa [← h] using hy : False))

def upperL (x : ℂ) := L x true / L x false
def upperR (y : ℂ) := R y false / R y true

theorem upper_left {x : ℂ} (hx : ‖x‖ < 1) : 0 < (upperL x).im := by
  rw [upperL,Complex.div_im,← sub_div]
  apply div_pos _ (Complex.normSq_pos.mpr (left_nonzero hx))
  simp [L]
  nlinarith [small_sq hx]

theorem upper_right {y : ℂ} (hy : ‖y‖ < 1) : 0 < (upperR y).im := by
  rw [upperR,Complex.div_im,← sub_div]
  apply div_pos _ (Complex.normSq_pos.mpr (right_nonzero hy))
  simp [R]
  nlinarith [small_sq hy]

def pairForm (b c : ℝ) (x y z w : ℂ) :=
  (1+x*z)*(1+y*w) +
    (c:ℂ)*(atSpin (unit true false) x z * atSpin (unit false true) y w +
            atSpin (unit false true) x z * atSpin (unit true false) y w) +
    ((b:ℂ)-1)*(atSpin (unit true true) x z * (1+y*w) +
      (1+x*z)*atSpin (unit true true) y w -
      2*atSpin (unit true true) x z*atSpin (unit true true) y w)

theorem pairForm_ne {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (h₁ : 1 ≤ b+c) (h₂ : b ≤ 1+c) (h₃ : c ≤ 1+b)
    {x y z w : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    pairForm b c x y z w ≠ 0 := by
  have hq := upper_quad hb hc h₁ h₂ h₃ (upper_left hx) (upper_left hy)
    (upper_right hz) (upper_right hw)
  have e (u v : ℂ) : 1+u*v = (L u false * R v false + L u true * R v true)/2 := by
    simp [L,R]
    ring_nf
    simp [Complex.I_sq]
    ring
  have hp := left_nonzero hx
  have hr := left_nonzero hy
  have hs := right_nonzero hz
  have ht := right_nonzero hw
  have eq : pairForm b c x y z w =
      L x false * L y false * R z true * R w true *
      cq b c (upperL x) (upperL y) (upperR z) (upperR w) / 4 := by
    simp only [pairForm,unit_form,e x z,e y w,cq,upperL,upperR]
    field_simp
    ring
  rw [eq]
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hp hr) hs) ht) hq)
    (by norm_num)

end XY.Square.Disk
