module

public import J1J2.CuspQuotient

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

theorem derivative_bound (hf : Time.Solution c F) (hc : Within D c) (hd : 0 < D)
    (hw : w.length ≤ 4) {A h : ℝ}
    (ha : ∀ t : ℝ, 0 ≤ t → 0 ≤ (F t w).re ∧ (F t w).re ≤ A)
    {m : ℕ} (hm : 0 < m) (hh : 0 < h) (hu : 32*D*(h*(m:ℝ)^2) ≤ 1/4) :
    h * (-Expansion.layer c (F 0) w).re ≤ 4 * (A + (1/2:ℝ)^(2*m+1)) := by
  have hf₀ := ha 0 le_rfl
  have ha' := hf₀.1.trans hf₀.2
  apply (mul_le_mul_of_nonneg_left (le_abs_self _) hh.le).trans
  rw [← start _ _ _ _ hm]
  apply Squares.endpoint _ hh (by positivity)
  intro i hi
  let t := h*((i:ℝ)+1)^2
  have ht : 0 ≤ t := by unfold t; positivity
  have hs : (i:ℝ)+1 ≤ m := by exact_mod_cast hi
  have hp : 32*D*t ≤ 1/4 := by
    apply le_trans _ hu
    unfold t
    gcongr
  have he := abs_le.mp ((Complex.abs_re_le_norm _).trans (small_error hf hc hd m hw ht hp))
  rw [Complex.sub_re,quotient] at he
  have h1 := ha t ht
  change t * |Squares.value _ _ t| ≤ _
  nth_rw 1 [← abs_of_nonneg ht]
  rw [← abs_mul]
  exact abs_le.mpr ⟨by linarith only [he,h1,hf₀],by linarith only [he,h1,hf₀]⟩

end Taylor

end CuspBound
end FrustratedXXZ
