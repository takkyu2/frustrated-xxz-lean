module

public import XXZ.BathPartition

/-!
# One-spin observables and the two-copy variational inequality
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bath

open Finset Matrix Mirror

variable {X I : Type} [Fintype X] [Fintype I] {L : ℕ}
  {ψ : Wave X} {u v w a c r s t K α β : ℝ} {i j : X}

inductive Probe
| x
| y
| z (a b : ℝ)

def Probe.atSite (D : Probe) (i : X) : Op X :=
  match D with
  | .x => pauliX i
  | .y => skewY i
  | .z a b => (a:ℂ) • (1:Op X) + ((b-a:ℝ):ℂ) • hop i i

def Z : Probe := .z 1 (-1)

theorem at_Z (i : X) : Z.atSite i = pauliZ i := by
  simp only [Z,Probe.atSite,pauliZ]
  push_cast
  module

variable (d : Partition X I) (A B : Probe) (p q : I)

theorem act_l : d.Acting (A.atSite (d.l p)) (A.atSite p) 1 := by
  have h (b : Bool) (ψ : Wave X) :
      d.pack (ladder (d.l p) b *ᵥ ψ) = ladder p b * d.pack ψ := by
    rw [d.act_l p b ψ,conjTranspose_one,mul_one]
  have hn (ψ : Wave X) : d.pack (hop (d.l p) (d.l p) *ᵥ ψ) = hop p p * d.pack ψ := by
    rw [hop,← Matrix.mulVec_mulVec,h,h,hop,Matrix.mul_assoc]
  intro ψ
  cases A <;> simp only [Probe.atSite,pauliX,skewY,conjTranspose_one,mul_one,
    Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    Matrix.add_mul,Matrix.sub_mul,Matrix.smul_mul,one_mul,← h,← hn] <;> rfl

theorem act_r : d.Acting (A.atSite (d.r p)) 1 (A.atSite p) := by
  have h (b : Bool) (ψ : Wave X) :
      d.pack (ladder (d.r p) b *ᵥ ψ) = d.pack ψ * (ladder p b)ᴴ := by
    rw [d.act_r p b ψ,one_mul]
  have hn (ψ : Wave X) : d.pack (hop (d.r p) (d.r p) *ᵥ ψ) = d.pack ψ * (hop p p)ᴴ := by
    rw [hop,← Matrix.mulVec_mulVec,h,h,hop,conjTranspose_mul,Matrix.mul_assoc]
  intro ψ
  cases A <;> simp only [Probe.atSite,pauliX,skewY,conjTranspose_one,mul_one,
    conjTranspose_add,conjTranspose_sub,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,
    Matrix.mul_add,Matrix.mul_sub,Matrix.mul_smul,one_mul,← h,← hn] <;> rfl

def obs (ψ : Wave X) (A B : Probe) (i j : X) := (ev ψ (A.atSite i * B.atSite j)).re

theorem lr (ψ : Wave X) :
    obs ψ A B (d.l p) (d.r q) = cross (d.pack ψ) (A.atSite p) (B.atSite q) := by
  rw [obs,((act_l d A p).mul (act_r d B q)).ev,mul_one,one_mul]

theorem rl (ψ : Wave X) :
    obs ψ A B (d.r q) (d.l p) = cross (d.pack ψ) (B.atSite p) (A.atSite q) := by
  rw [obs,((act_r d A q).mul (act_l d B p)).ev,one_mul,mul_one]

theorem gain (ψ : Wave X) :
    2 * obs ψ A B (d.l p) (d.r q) ≤
      obs (d.front ψ) A A (d.l p) (d.r p) + obs (d.back ψ) B B (d.l q) (d.r q) := by
  rw [lr,lr,lr,d.pack_front,d.pack_back]
  exact reflection ..

end XY.Square.Bath
