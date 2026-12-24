module

public import XXZ.TorWeight

/-!
# Recovering the part of the nearest-neighbour sum from the negative half of the zone
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Momentum

open Finset Matrix Instrument Pulse.Axis

variable {L n j : ℕ} {t K r s a b A B C D J x y z : ℝ}
  {m : ℤ} {ψ : Wave (Site L)} {q : Bool} {p : Site L} {ω : State}

def dark (L : ℕ) (S : Site L → ℝ) :=
  (∑ p, max 0 (-gamma p) * S p) / volume L

theorem per_mode_dark (hy : x ≤ 1) (hs : 0 ≤ s)
    (hm : 4*(1-x)*s^2 ≤ A+B*x) (hr : 0 < r) (n : ℕ)
    (hc : 0 ≤ C) (hw : 0 ≤ y) (he : 1-y ≤ C*(1-x)) :
    4*r*(x*s+max 0 (-x)*s-y*s-C/((n:ℝ)+1)*s) ≤
      (r^2+A)*charge 1 n x + B*charge 2 n x := by
  rcases le_total x 0 with hx|hx
  · simp only [charge,max_eq_left hx,max_eq_right (neg_nonneg.mpr hx),neg_mul,add_neg_cancel,
      zero_pow (by decide : 1 ≠ 0),zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,add_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (sub_nonpos.mpr ((sub_nonpos.mpr (mul_nonneg hw hs)).trans (by positivity)))
  rw [max_eq_left (neg_nonpos.mpr hx),zero_mul,add_zero]
  exact per_mode hy hs hm hr n hc hw he

theorem Profile.paid {S : Site L → ℝ} {f : Cell → ℝ} {F : Finset Cell}
    (h : Profile S f A B) (hr : 0 < r) (n : ℕ) (hc : 0 ≤ C)
    (hw : ∀ p : Site L, 1-test F p ≤ C * (1-gamma p)) :
    4*r*(near f + dark L S - Gram.square f F - C/((n:ℝ)+1)*f 0) ≤
      (r^2+A)*avg L (charge 1 n) + B*avg L (charge 2 n) := by
  have hh := sum_le_sum (s := univ) fun p _ =>
    per_mode_dark (gamma_hi p) (h.pos p) (h.bound p) hr n hc (test_nonneg F p) (hw p)
  simp only [← mul_sum,sum_add_distrib,sum_sub_distrib,h.origin,h.first,h.window] at hh
  rw [avg,avg,dark]
  have hv := volume_pos L
  field_simp at hh ⊢
  linarith only [hh]

end XY.Square.Momentum
