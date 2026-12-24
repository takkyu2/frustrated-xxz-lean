module

public import XXZ.DiskCompare

/-!
# Stability of an arbitrary spatial perturbation of the chemical potential
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

open Ray

namespace Port


open Disk Upper
variable {X : Type} [Fintype X] {v : ℝ} {z : ℂ}

theorem field_ne (hv : 0 ≤ v) (hz : ‖z‖ ≤ v) {s : ℝ} (hs : 0 < s) (ht : 0 < 1+s*(-v))
    {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    (1 + x*y) + (s:ℂ)*((v:ℂ)*(1-x*y) + z*((1-x)*(1-y)/2)) ≠ 0 := by
  have hl : ‖x*y‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) hy.le).trans_lt hx
  have he : ‖(1-x)*(1-y)/2‖ ≤ 2 := by
    rw [norm_div,norm_mul]
    norm_num
    have h₁ := norm_sub_le (1:ℂ) x
    have h₂ := norm_sub_le (1:ℂ) y
    rw [norm_one] at h₁ h₂
    linarith only [mul_le_mul (show ‖1-x‖ ≤ 2 by linarith) (show ‖1-y‖ ≤ 2 by linarith)
      (norm_nonneg _) (by norm_num)]
  have hu : ‖(s:ℂ)*z*((1-x)*(1-y)/2)‖ ≤ s*v*2 := by
    rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hz hs.le) he (norm_nonneg _) (by positivity)
  intro h
  have heq : ((1+s*v:ℝ):ℂ) =
      -((((1-s*v:ℝ):ℂ)*(x*y)) + ((s:ℂ)*z*((1-x)*(1-y)/2))) := by
    push_cast
    linear_combination h
  have hh := norm_add_le (((1-s*v:ℝ):ℂ)*(x*y)) ((s:ℂ)*z*((1-x)*(1-y)/2))
  rw [← neg_eq_iff_eq_neg.mpr heq,norm_neg,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by positivity),norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by linarith)] at hh
  linarith [mul_lt_mul_of_pos_left hl (show 0 < 1-s*v by linarith)]

theorem field_gen (i : X) (hv : 0 ≤ v) (hz : ‖z‖ ≤ v) :
    Generates (changeBasis (v • W i + z • hop i i)) := by
  apply gen_amp
  filter_upwards [self_mem_nhdsWithin,small_pos (-v)] with s hs ht x y hx hy
  have e := site_factor i 1 x y
  rw [put_one,atSpin_one] at e
  have h : amp (W i) x y = (1-x i*y i) * ∏ k ∈ univ.erase i, (1+x k*y k) := by
    rw [W,amp_smul,amp_sub,← local_ladder,← local_ladder,site_factor,site_factor,
      unit_form,unit_form]
    simp only [L,R,Bool.not_true,Bool.not_false,ite_true,Bool.false_eq_true,ite_false]
    ring_nf
    simp [Complex.I_sq]
  have hh : amp (hop i i) x y = ((1-x i)*(1-y i)/2) *
      ∏ k ∈ univ.erase i, (1+x k*y k) := by
    rw [← local_number,site_factor,unit_form]
    simp only [L,R,ite_true]
    ring_nf
    simp [Complex.I_sq]
    ring
  rw [e,amp_add,← Complex.coe_smul,amp_smul,amp_smul,h,hh,
    ← mul_assoc,← mul_assoc z,← add_mul,← mul_assoc,← add_mul]
  exact mul_ne_zero (field_ne hv hz hs ht (hx i) (hy i)) (spectators hx hy _)

end Port

end XY.Square.Pulse
