module

public import XXZ.RotationField

/-!
# Exact double commutators with the full bond Hamiltonian
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Instrument


open Matrix

variable {X E : Type} [Fintype X] [Fintype E]

theorem centered_piece (t K : ℝ) {i j : X} (h : i ≠ j) :
    piece t K (2*K) i j =
      (-2*(t:ℂ)) • (spinX i * spinX j - skewY i * skewY j) +
      (K:ℂ) • (spinZ i * spinZ j - (1/4:ℂ) • (1:Op X)) := by
  unfold piece spinX spinZ skewY
  have he : hop j i = ladder i false * ladder j true := (ladder_commute h false true).symm
  rw [he,show hop i j = ladder i true * ladder j false from rfl]
  simp only [Matrix.smul_mul,Matrix.mul_smul,Matrix.add_mul,Matrix.mul_add,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.one_mul,Matrix.mul_one]
  push_cast
  module

def osc (A H : Op X) := -adOp A (adOp A H)

theorem osc_eq {A : Op X} (ha : Aᴴ = A) (H : Op X) :
    dissipate H A 0 = osc A H := by
  rw [dissipate,ha,osc,adOp,adOp]
  noncomm_ring

theorem osc_local (A : Op X) (G : Graph X E) (t K μ : ℝ) :
    osc A (localH G t K μ) = ∑ e, osc A (piece t K μ (G.site e) (G.tip e)) := by
  simp only [osc,localH,ad_sum,Finset.sum_neg_distrib]

theorem osc_z (u : X → ℝ) (t K μ : ℝ) (i j : X) :
    osc (mode spinZ u) (piece t K μ i j) =
      ((t*(u i - u j)^2 : ℝ):ℂ) • (hop i j + hop j i) := by
  have hz (k : X) : adOp (mode spinZ u) (hop k k) = 0 := by simp [ad_mode_hop]
  simp only [piece,osc,ad_smul,ad_linear,ad_sub,ad_product,hz,zero_mul,mul_zero,add_zero,
    smul_zero,sub_zero,ad_mode_hop]
  push_cast
  module

theorem osc_x (u : X → ℝ) (t K : ℝ) {i j : X} (h : i ≠ j) :
    osc (mode spinX u) (piece t K (2*K) i j) =
      ((-2*t*((u i)^2+(u j)^2)-2*K*u i*u j:ℝ):ℂ) • (skewY i * skewY j) +
      ((-K*((u i)^2+(u j)^2)-4*t*u i*u j:ℝ):ℂ) • (spinZ i * spinZ j) := by
  have hz : adOp (mode spinX u) (1:Op X) = 0 := by simp [adOp]
  simp only [centered_piece t K h,osc,ad_smul,ad_linear,ad_sub,ad_product,
    ad_mode_xx,ad_mode_xy,ad_mode_xz,hz,show adOp (mode spinX u) 0 = 0 by simp [adOp],zero_mul,mul_zero,add_zero,smul_zero,sub_zero,
    Matrix.smul_mul,Matrix.mul_smul]
  push_cast
  module

end XY.Square.Instrument
