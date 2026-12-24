module

public import J1J2.CuspPolynomial

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix Finset

namespace CuspBound

open Cusp Time Expansion Selection Pulse.Iso Neel
open scoped ComplexOrder


namespace Taylor

variable {c : Weights} {D y : ℝ} {F : ℝ → State} {w : Word Cell}

open Set

/-- Compare with the exact solution by the same scalar barrier as in
Picard uniqueness. The polynomial is not assumed to solve the equation. -/
theorem remainder (hf : Time.Solution c F) (hc : Within D c) (hd : 0 < D)
    (n m : ℕ) (hw : w.length ≤ 4*(m+1)) (hy : 0 ≤ y) :
    ‖F y w - series c (F 0) n y w‖ ≤ Time.error D y m n := by
  induction n generalizing m y w with
  | zero =>
    simp only [series,range_zero,sum_empty,Pi.zero_apply,sub_zero,Time.error,pow_zero,
      Nat.choose_zero_right,Nat.cast_one,mul_one]
    linarith [hf.small w y hy]
  | succ n ih =>
    let f (x : ℝ) := F x w - series c (F 0) (n+1) x w
    let g (x : ℝ) := -Expansion.layer c (F x - series c (F 0) n x) w
    have hv (x) (hx : 0 ≤ x) : HasDerivWithinAt f (g x) (Ici 0) x := by
      unfold g
      rw [Time.layer_sub,neg_sub']
      exact (hf.deriv w x hx).sub (poly c (F 0) w x n).hasDerivWithinAt
    have ht : ∀ x, HasDerivAt (fun t => Time.error D t m (n+1))
        (4*(m+1)*(8*D)*Time.error D x (m+1) n) x := by
      intro x
      simpa only [sub_zero] using Time.derivative D 0 m n x
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (f := f) (f' := g) (a := 0) (b := y)
      (fun x hx => ((hv x hx.1).mono Icc_subset_Ici_self).continuousWithinAt)
      (fun x hx => (hv x hx.1).mono (Ici_subset_Ici.mpr hx.1))
      (B := fun x => Time.error D x m (n+1))
      (by simp [Time.error,f,origin]) ht ?_ (right_mem_Icc.mpr hy)
    intro x hx
    have hx' := hx.1
    have he : 0 ≤ Time.error D x (m+1) n := by unfold Time.error; positivity
    unfold g
    rw [norm_neg]
    refine (hc.layer_bound he w ?_).trans ?_
    · intro v hv'
      exact ih (m+1) (w := v) (by omega) hx.1
    have ha : (w.length:ℝ) ≤ 4*((m:ℝ)+1) := by exact_mod_cast hw
    gcongr

end Taylor

end CuspBound
end FrustratedXXZ
