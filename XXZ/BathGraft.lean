module

public import XXZ.BathChannel

/-!
# Eliminating one auxiliary endpoint by reflection
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bath

open Finset Matrix Mirror

variable {X I : Type} [Fintype X] [Fintype I] {L : ℕ}
  {ψ : Wave X} {u v w a c r s t K α β : ℝ} {i j : X} {B : Frame}

variable (d : Partition X I) (p q : I)

theorem graft_l (B : Frame) (ψ : Wave X) :
    2 * graft B ψ (d.l p) (d.r q) ≤ base B (d.front ψ) (d.l p) (d.r p) := by
  have hx := x_debit (d.back ψ) (d.dis q q) B.hr
  have hy := y_debit (d.back ψ) (d.dis q q) B.hr
  have hz := z_debit (d.back ψ) B.a (-1) (d.l q) (d.r q)
  simp only [(back_pt d _ q ψ).1,(back_pt d _ q ψ).2,neg_sq,one_pow] at hx hy hz
  unfold graft base due
  linarith only [mul_le_mul_of_nonneg_left (gain_r d p q ψ B.c .x) B.hu,
    mul_le_mul_of_nonneg_left (gain_r d p q ψ B.c .y) B.hv,
    mul_le_mul_of_nonneg_left (gain d Z (.z B.a (-1)) p q ψ) B.hw,
    mul_le_mul_of_nonneg_left hx (mul_nonneg B.hu (sq_nonneg B.c)),
    mul_le_mul_of_nonneg_left hy (mul_nonneg B.hv (sq_nonneg B.c)),
    mul_le_mul_of_nonneg_left hz B.hw]

theorem graft_r (B : Frame) (ψ : Wave X) :
    2 * graft B ψ (d.r p) (d.l q) ≤ base B (d.back ψ) (d.l p) (d.r p) := by
  have hx := x_debit (d.front ψ) (d.dis q q) B.hr
  have hy := y_debit (d.front ψ) (d.dis q q) B.hr
  have hz := z_debit (d.front ψ) B.a (-1) (d.l q) (d.r q)
  simp only [(front_pt d _ q ψ).1,(front_pt d _ q ψ).2,neg_sq,one_pow] at hx hy hz
  unfold graft base due
  rw [flip_crossed d Z]
  linarith only [mul_le_mul_of_nonneg_left (gain_l d p q ψ B.c .x) B.hu,
    mul_le_mul_of_nonneg_left (gain_l d p q ψ B.c .y) B.hv,
    mul_le_mul_of_nonneg_left (gain d (.z B.a (-1)) Z q p ψ) B.hw,
    mul_le_mul_of_nonneg_left hx (mul_nonneg B.hu (sq_nonneg B.c)),
    mul_le_mul_of_nonneg_left hy (mul_nonneg B.hv (sq_nonneg B.c)),
    mul_le_mul_of_nonneg_left hz B.hw]

end XY.Square.Bath
