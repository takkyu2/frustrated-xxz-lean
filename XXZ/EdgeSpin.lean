module

public import XXZ.Amplitude
public import XXZ.Source

/-!
# Local tangent generators for interacting spin evolution
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Disk

open Finset

variable {X : Type} [Fintype X]

def tilt (i j : X) := hop i i + hop j j - (2:ℂ) • (hop i i * hop j j)

theorem edge_amp {i j : X} (h : i ≠ j) (t K s : ℝ) (x y : X → ℂ) :
    amp 1 x y + (s:ℂ) * amp ((t:ℂ) • (hop i j + hop j i) + ((K/2:ℝ):ℂ) • tilt i j) x y =
    pairForm (1+s*(K/2)) (s*t) (x i) (x j) (y i) (y j) *
      ∏ k ∈ (univ.erase i).erase j, (1+x k*y k) := by
  have h₀ : amp 1 x y = (1+x i*y i) * (1+x j*y j) *
      ∏ k ∈ (univ.erase i).erase j, (1+x k*y k) := by
    simpa only [put_one,one_mul,atSpin_one] using edge_factor h 1 1 x y
  have h₁ := edge_factor h (unit true true) 1 x y
  have h₂ := edge_factor h 1 (unit true true) x y
  rw [local_number,put_one,mul_one,atSpin_one] at h₁
  rw [local_number,put_one,one_mul,atSpin_one] at h₂
  have h₃ := edge_factor h (unit true true) (unit true true) x y
  rw [local_number,local_number] at h₃
  have h₄ := edge_factor h (unit true (!true)) (unit false (!false)) x y
  have h₅ := edge_factor h (unit false (!false)) (unit true (!true)) x y
  rw [local_ladder,local_ladder,← hop] at h₄
  rw [local_ladder,local_ladder,ladder_commute h,← hop] at h₅
  simp only [h₀,tilt,amp_add,amp_sub,amp_smul,h₁,h₂,h₃,h₄,h₅,pairForm,
    Bool.not_false,Bool.not_true,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_one]
  ring

theorem small_pos (c : ℝ) : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < 1+s*c := by
  have hc : Continuous (fun s : ℝ => 1+s*c) := by fun_prop
  exact (hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds).eventually
    (lt_mem_nhds (by simp : (0:ℝ) < 1+0*c))

theorem edge_gen {i j : X} (h : i ≠ j) {t K : ℝ} (ht : 0 ≤ t) (hk : |K| ≤ 2*t) :
    Generates (changeBasis ((t:ℂ) • (hop i j + hop j i) + ((K/2:ℝ):ℂ) • tilt i j)) := by
  apply gen_amp
  filter_upwards [small_pos (K/2),small_pos (-t),self_mem_nhdsWithin] with s hb he hs x y hx hy
  change 0 < s at hs
  have hm := mul_le_mul_of_nonneg_left (abs_le.mp hk).1 hs.le
  have hp := mul_le_mul_of_nonneg_left (abs_le.mp hk).2 hs.le
  rw [edge_amp h]
  exact mul_ne_zero (pairForm_ne hb.le (mul_nonneg hs.le ht) (by linarith)
    (by linarith) (by linarith) (hx i) (hx j) (hy i) (hy j)) (spectators hx hy _)

theorem site_gen (i : X) (M : Mat) (c : ℂ)
    (h : ∀ᶠ s : ℝ in 𝓝[>] 0, ∀ x y : ℂ, ‖x‖ < 1 → ‖y‖ < 1 →
      (1+x*y) + (s:ℂ)*c*atSpin M x y ≠ 0) :
    Generates (changeBasis (c • tensor (put i M))) := by
  apply gen_amp
  filter_upwards [h] with s hs x y hx hy
  have e := site_factor i 1 x y
  rw [put_one,atSpin_one] at e
  rw [e,amp_smul,site_factor,← mul_assoc,← mul_assoc,← add_mul]
  exact mul_ne_zero (hs _ _ (hx i) (hy i)) (spectators hx hy _)

theorem upper_id (x y : ℂ) :
    1+x*y = (L x false * R y false + L x true * R y true)/2 := by
  simp [L,R]
  ring_nf
  simp [Complex.I_sq]
  ring

theorem ne_im {z : ℂ} (h : 0 < z.im) : z ≠ 0 := fun e => by simp [e] at h

theorem number_gen (i : X) (c : ℝ) : Generates (changeBasis ((c:ℂ) • hop i i)) := by
  rw [← local_number]
  apply site_gen
  filter_upwards [small_pos c] with s hs x y hx hy
  have hl := left_nonzero hx
  have hr := right_nonzero hy
  have e : (1+x*y) + (s:ℂ)*c*atSpin (unit true true) x y =
      L x false * R y true / 2 * (upperR y + ((1+s*c:ℝ):ℂ)*upperL x) := by
    rw [unit_form,upper_id]
    unfold upperR upperL
    push_cast
    field_simp
    ring
  rw [e]
  apply mul_ne_zero (div_ne_zero (mul_ne_zero hl hr) (by norm_num))
  apply ne_im
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  exact add_pos (upper_right hy) (mul_pos hs (upper_left hx))

theorem destroy_gen (i : X) {a : ℂ} (ha : 0 ≤ a.im) :
    Generates (changeBasis (a • ladder i false)) := by
  rw [← local_ladder]
  apply site_gen
  filter_upwards [self_mem_nhdsWithin] with s hs x y hx hy
  change 0 < s at hs
  have hl := left_nonzero hx
  have hr := right_nonzero hy
  have e : (1+x*y) + (s:ℂ)*a*atSpin (unit false true) x y =
      L x false * R y true / 2 * (upperR y + upperL x + (s:ℂ)*a) := by
    rw [unit_form,upper_id]
    unfold upperR upperL
    field_simp
  rw [Bool.not_false,e]
  apply mul_ne_zero (div_ne_zero (mul_ne_zero hl hr) (by norm_num))
  apply ne_im
  simp only [Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
  exact add_pos_of_pos_of_nonneg (add_pos (upper_right hy) (upper_left hx)) (by positivity)

theorem create_gen (i : X) {a : ℂ} (ha : a.im ≤ 0) :
    Generates (changeBasis (a • ladder i true)) := by
  rw [← local_ladder]
  apply site_gen
  filter_upwards [self_mem_nhdsWithin] with s hs x y hx hy
  change 0 < s at hs
  have hl := left_nonzero hx
  have hr := right_nonzero hy
  have hx' := ne_im (upper_left hx)
  have hy' := ne_im (upper_right hy)
  have e : (1+x*y) + (s:ℂ)*a*atSpin (unit true false) x y =
      L x false * R y true / 2 * (upperR y + upperL x + (s:ℂ)*a*upperL x*upperR y) := by
    rw [unit_form,upper_id]
    unfold upperR upperL
    field_simp
  rw [Bool.not_true,e,show upperR y + upperL x + (s:ℂ)*a*upperL x*upperR y =
    upperL x * upperR y * ((upperL x)⁻¹+(upperR y)⁻¹+(s:ℂ)*a) by field_simp]
  apply mul_ne_zero (div_ne_zero (mul_ne_zero hl hr) (by norm_num))
  apply mul_ne_zero (mul_ne_zero hx' hy')
  apply neg_ne_zero.mp
  apply ne_im
  simp only [Complex.neg_im,Complex.add_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,add_zero,Complex.inv_im]
  exact neg_pos.mpr (add_neg_of_neg_of_nonpos (add_neg
    (div_neg_of_neg_of_pos (neg_neg_of_pos (upper_left hx)) (Complex.normSq_pos.mpr hx'))
    (div_neg_of_neg_of_pos (neg_neg_of_pos (upper_right hy)) (Complex.normSq_pos.mpr hy')))
    (mul_nonpos_of_nonneg_of_nonpos hs.le ha))

end XY.Square.Disk
