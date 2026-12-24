module

public import XXZ.TorGap

/-!
# A one-mode real perturbation with cost proportional to the Laplace eigenvalue
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Momentum

open Finset Real

open Matrix Instrument Pulse.Axis

variable {L : ℕ} {p : Site L} {t K r s d A B : ℝ} {ψ : Wave (Site L)} {q : Bool}
  {u v : Site L → ℝ}

def axis (q : Bool) (x : Site L) : Op (Site L) :=
  if q then ((color L x):ℂ) • spinZ x else spinX x

def mean (q : Bool) (ψ : Wave (Site L)) (x : Site L) := (ev ψ (axis q x)).re

theorem adj (q : Bool) (x : Site L) : (axis q x)ᴴ = axis q x := by
  cases q <;> simp [axis,Instrument.x_adj,conjTranspose_smul,spin_adjoint]

theorem pullback (q : Bool) (ψ : Wave (Site L)) (u : Site L → ℝ) :
    (ev ψ (Instrument.mode (axis q) u)).re = ∑ x, u x * mean q ψ x := by
  simp only [Instrument.mode,ev_sum,Complex.re_sum,ev_smul,Complex.re_ofReal_mul,mean]

theorem wpos (q : Bool) (ht : 0 ≤ t) (hk : 0 ≤ K) : 0 ≤ Instrument.weight q t K := by
  cases q <;> simp [Instrument.weight] <;> linarith

theorem split_cost (hl : Even (L+3)) (ht : 0 ≤ t) (hk : 0 ≤ K)
    (q : Bool) (ψ : Wave (Site L)) :
    Instrument.weight q t K / 2 * dir (mean q ψ) (mean q ψ) ≤
      Mirror.total (Mirror.fee t K) ψ := by
  rw [dir,Mirror.total,mul_sum]
  refine sum_le_sum fun a _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  cases q
  · simp only [Instrument.weight,axis,mean,Bool.false_eq_true,ite_false,spinX_re,Mirror.fee]
    linarith only [mul_nonneg hk (sq_nonneg
      (Mirror.qz ψ i + Mirror.qz ψ (i + project L (step a))))]
  · simp only [Instrument.weight,axis,mean,ite_true,ev_smul,Complex.re_ofReal_mul,Mirror.fee,
      color_step hl,Mirror.qz]
    have he := color_unit i
    have hh := mul_nonneg ht (sq_nonneg (Mirror.px ψ i - Mirror.px ψ (i + project L (step a))))
    linear_combination hh + K/2*((ev ψ (spinZ i)).re +
      (ev ψ (spinZ (i + project L (step a)))).re)^2*he

theorem eig.charge (h : eig u d) (v : Site L → ℝ) (s : ℝ) :
    2*s*d*(∑ x, u x * v x) - s^2*d*(∑ x, u x * u x) ≤ dir v v := by
  have hd : 0 ≤ dir (fun x => v x - s*u x) (fun x => v x - s*u x) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _
  rw [mul_assoc (2*s),mul_assoc (s^2),← h.form,← h.form,sub_le_iff_le_add,← sub_nonneg]
  unfold dir at hd ⊢
  convert hd using 1
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

end Momentum

end XY.Square
