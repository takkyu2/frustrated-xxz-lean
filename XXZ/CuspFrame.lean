module

public import XXZ.CuspSlide

/-!
# Rotation around the ordered direction fixes the state and opposite tilts have the same cell mean
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Cusp

open Finset CellOrder Neel Pulse.Axis

variable {t K μ a b p q : ℝ} {L : ℕ} {ω η ξ : State}
  {x y : Cell} {z : ℂ}

theorem flip_tilt (ht : 0 < t) (he : Top t η) (hs : a^2+b^2=1) :
    cellMean 1 (meridian a (-b) η) = cellMean 1 (meridian a b η) := by
  have h := pure_turn (by decide : Even (1+3)) hs (top_point ht he 1)
  have hs' : a^2+(-b)^2 = 1 := by simpa using hs
  have ha : meridian a (-b) η = slide plane (meridian a b η) (step false) := by
    refine unique_vector ht (by decide) he (slide_point h _) (pure_turn (by decide) hs'
      (top_point ht he 1)) ?_ ?_
    · rw [swap_x ht h]
      apply Complex.ext
      · change sx _ 0 = sx _ 0
        rw [meridian_x he.1.1.1,meridian_x he.1.1.1,(he.base ht).2.2]
        simp [Neel.cosine]
      · change sy _ 0 = sy _ 0
        rw [meridian_y hs' he.1.1.1,meridian_y hs he.1.1.1]
    · rw [swap_z ht h,meridian_z hs' he.1.1.1,meridian_z hs he.1.1.1,(he.base ht).2.2]
      simp [sine]
  rw [ha,slide_mean h.min.1]

theorem stabilize (ht : 0 < t) (he : Top t η) (hs : a^2+b^2=1) :
    meridian a b (phase Complex.I η) = phase Complex.I η := by
  have h := pure_phase Complex.norm_I (top_point ht he 1)
  have hl := h.min.1.1
  have hx : sx (phase Complex.I η) 0 = 0 := by
    rw [sx,phase_b,Complex.mul_re,Complex.I_re,Complex.I_im,zero_mul,one_mul]
    exact sub_eq_zero.mpr (he.base ht).2.1.symm
  have hz : sz (phase Complex.I η) 0 = 0 := (phase_z Complex.norm_I η 0).trans (he.base ht).2.2
  refine unique_vector ht (by decide) he h (pure_turn (by decide) hs h) ?_ ?_
  · apply Complex.ext
    · change sx _ 0 = sx _ 0
      rw [meridian_x hl,hx,hz,mul_zero,mul_zero,sub_zero]
    exact meridian_y hs hl 0
  rw [meridian_z hs hl,hx,hz,mul_zero,mul_zero,add_zero]

end XY.Square.Cusp
