module

public import XXZ.BathDebit

/-!
# Paying for a qubit on each open arm
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bath

open Finset Matrix Mirror

variable {X I : Type} [Fintype X] [Fintype I] {L : ℕ}
  {ψ : Wave X} {u v w a c r s t K α β : ℝ} {i j : X}

structure Frame where
  u : ℝ
  v : ℝ
  w : ℝ
  a : ℝ
  c : ℝ
  r : ℝ
  hu : 0 ≤ u
  hv : 0 ≤ v
  hw : 0 ≤ w
  hr : 0 < r

variable {B : Frame}

def base (B : Frame) (ψ : Wave X) (i j : X) :=
  B.u * obs ψ .x .x i j + B.v * obs ψ .y .y i j + B.w * obs ψ Z Z i j

def due (B : Frame) (ψ : Wave X) (j : X) :=
  ((B.u+B.v)*B.c^2 * point ψ (.z B.r B.r⁻¹) j +
    B.w * point ψ (.z (B.a^2) 1) j)/2

def graft (B : Frame) (ψ : Wave X) (i j : X) :=
  B.u * (B.c * obs ψ .x .x i j) + B.v * (B.c * obs ψ .y .y i j) +
    B.w * obs ψ Z (.z B.a (-1)) i j - due B ψ j

theorem base_comm (B : Frame) (ψ : Wave X) (i j : X) :
    base B ψ i j = base B ψ j i := by
  simp only [base,obs,at_Z,show ∀ i : X, Probe.x.atSite i = pauliX i from fun _ => rfl,
    show ∀ i : X, Probe.y.atSite i = skewY i from fun _ => rfl,(x_x i j).eq,(y_y i j).eq,(z_z i j).eq]

variable (d : Partition X I) (p q : I)

theorem joined (B : Frame) (ψ : Wave X) :
    2 * base B ψ (d.l p) (d.r p) ≤
      base B (d.front ψ) (d.l p) (d.r p) + base B (d.back ψ) (d.l p) (d.r p) := by
  unfold base
  linarith only [mul_le_mul_of_nonneg_left (gain d .x .x p p ψ) B.hu,
    mul_le_mul_of_nonneg_left (gain d .y .y p p ψ) B.hv,
    mul_le_mul_of_nonneg_left (gain d Z Z p p ψ) B.hw]

theorem gain_r (ψ : Wave X) (c : ℝ) (A : Probe) :
    2 * (c * obs ψ A A (d.l p) (d.r q)) ≤
    obs (d.front ψ) A A (d.l p) (d.r p) + c^2 * obs (d.back ψ) A A (d.l q) (d.r q) := by
  rw [lr,lr,lr,d.pack_front,d.pack_back]
  have he := reflection (d.pack ψ) (A.atSite p) ((c:ℂ) • A.atSite q)
  simp only [cross,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,
    Matrix.mul_smul,trace_smul,smul_eq_mul,Complex.re_ofReal_mul] at *
  linarith only [he]

theorem gain_l (ψ : Wave X) (c : ℝ) (A : Probe) :
    2 * (c * obs ψ A A (d.r p) (d.l q)) ≤
    c^2 * obs (d.front ψ) A A (d.l q) (d.r q) + obs (d.back ψ) A A (d.l p) (d.r p) := by
  rw [rl,lr,lr,d.pack_front,d.pack_back]
  have he := reflection (d.pack ψ) ((c:ℂ) • A.atSite q) (A.atSite p)
  simp only [cross,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,Matrix.smul_mul,
    Matrix.mul_smul,trace_smul,smul_eq_mul,Complex.re_ofReal_mul] at *
  linarith only [he]

end XY.Square.Bath
