module

public import XXZ.Sphere
public import XXZ.BoardResult
public import XXZ.CellVariance
public import XXZ.CenterCircle

/-!
# The isotropic squared radius and the selection of transverse order
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Corner

open Finset CellOrder Pulse.Axis

variable {t K r s : ℝ} {ω η : State}

theorem plane_zero (ht : 0 < t) (hk : 0 < K) (hu : K < 2*t) (hw : Minimizes t K (2*K) ω) :
    bz ω = 0 := by
  have h := above ht hk (periodic_of_min hw 1) (a := 0) (fun ξ hξ =>
    (mag_ti ((away ht (.inl (by rwa [abs_of_pos hk]))).mp hξ).1).le)
  rw [mean_of_ti hw.1,zero_pow (by decide : 2 ≠ 0)] at h
  exact le_antisymm h (bz_range hw.1).1

theorem read_mag (h : ∀ x, stagger x * ((corr ω x x).re - 1/2) = r) : mag ω = r := by
  have he (i : Site 1) : color 1 i * occAt ω (liftSite 1 i) = r + (1/2) * color 1 i := by
    change stagger (liftSite 1 i) * (corr ω (liftSite 1 i+0) (liftSite 1 i+0)).re =
      r + (1/2) * stagger (liftSite 1 i)
    rw [add_zero]
    linarith only [h (liftSite 1 i)]
  rw [mag_formula]
  simp only [he]
  have ha (f g : Site 1 → ℝ) :
      block 1 (fun i => f i + g i) = block 1 f + block 1 g := by
    simp only [block,smul_add,sum_add_distrib]
  rw [ha,block_const,← block_mul,color_zero four,mul_zero,add_zero]

theorem pure_eq (ht : 0 < t) (hw : Pure t (2*t) (2*(2*t)) 1 ω) :
    condensate (cellMean 1 ω) + bz (cellMean 1 ω) = M t (2*t) (2*(2*t)) ^ 2 / 4 := by
  obtain ⟨_,F,_,_,_,_,hf,hp,_⟩ := Neel.main _ ht
  rw [show 4*t = 2*(2*t) by ring] at hf hp
  obtain ⟨d,rfl⟩ := (hp 1 four ω).mp (Neel.at_even.mpr hw)
  have hm := read_mag (ω := F d) (fun x => ((hf d).2 x).2)
  have ha : amplitude (F d) = ((M t (2*t) (2*(2*t))/2 : ℝ) : ℂ)*d.val.1 := ((hf d).2 0).1
  rw [hw.condensed ht (by positivity),bragg ht (by positivity) hw,hm,ha,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  linear_combination (M t (2*t) (2*(2*t))/2)^2 * d.property

end XY.Square.Corner
