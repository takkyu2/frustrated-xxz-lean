module

public import XXZ.BathBest

/-!
# Eliminating every auxiliary coupling on an even torus
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bath

open Finset Matrix Mirror

variable {X I : Type} [Fintype X] [Fintype I] {L : ℕ}
  {ψ : Wave X} {u v w a c r s t K α β : ℝ} {i j : X} {B : Frame}
variable {a b : Bool} {x y : Site L} {φ : Wave (Node L)}

theorem physical (h : Even (L+3)) (B : Frame) (hφ : mass φ = 1) :
    ∃ ψ : Wave (Node L), mass ψ = 1 ∧ value B true φ ≤ value B false ψ := by
  obtain ⟨ψ,hψ,hb,hc⟩ := choose B L
  refine ⟨ψ,hψ,(hb φ hφ).trans ?_⟩
  unfold value
  refine sum_le_sum fun a _ => sum_le_sum fun x _ => ?_
  let y := x+project L (step a)
  let d := splitGrid h a y
  have hf := (d.front_mass ψ).trans hψ
  have hg := (d.back_mass ψ).trans hψ
  have hm (f : Bool) :
      0 ≤ 2*(value B f (d.front ψ) + value B f (d.back ψ) - 2*value B f ψ) := by
    unfold d
    rw [← value_change h B f ψ a y]
    exact sum_nonneg fun b _ => sum_nonneg fun z _ => change_ge ..
  have ht := hb _ hf
  have hu := hb _ hg
  have hv := hc _ hf (by linarith only [hm true,ht,hu])
  have hw := hc _ hg (by linarith only [hm true,ht,hu])
  have hj : ∑ b : Bool, ∑ z : Site L, change h B false ψ a y b z = 0 := by
    rw [value_change]
    change 2*(value B false (d.front ψ)+value B false (d.back ψ)-2*value B false ψ) = 0
    linarith only [hv,hw,hm false]
  have hz := (sum_eq_zero_iff_of_nonneg (fun b _ =>
    sum_nonneg (fun z _ => change_ge h B false ψ a y b z))).mp hj a (mem_univ _)
  have hx := (sum_eq_zero_iff_of_nonneg (fun z _ =>
    change_ge h B false ψ a y a z)).mp hz x (mem_univ _)
  have ha := change_across h B false ψ (cutting h a x)
  change 4 * (evaluate B true ψ a x - evaluate B false ψ a x) ≤ change h B false ψ a y a x at ha
  linarith only [hx,ha]

end XY.Square.Bath
