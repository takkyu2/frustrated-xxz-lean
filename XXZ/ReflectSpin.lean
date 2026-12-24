module

public import XXZ.Split
public import XXZ.Checkerboard

/-!
# Occupation and hopping matrices under reflection across a cut
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Mirror


namespace Cut

open Matrix
variable {X I : Type} [Fintype X] [Fintype I] (d : Cut X I)

theorem act_l (i : I) (c : Bool) : d.Acting (ladder (d.l i) c) (ladder i c) 1 := by
  intro ψ
  rw [conjTranspose_one,mul_one]
  ext a b
  change (ladder (d.l i) c *ᵥ ψ) (d.join (a,b)) =
    (ladder i c *ᵥ (fun z => ψ (d.join (z,b)))) a
  rw [ladder_apply,ladder_apply,join_l,update_l]

theorem act_r (i : I) (c : Bool) : d.Acting (ladder (d.r i) c) 1 (ladder i (!c)) := by
  intro ψ
  rw [one_mul]
  ext a b
  change (ladder (d.r i) c *ᵥ ψ) (d.join (a,b)) = _
  rw [ladder_apply,join_r,update_r]
  have he : (d.pack ψ * (ladder i (!c))ᴴ) a b =
      (ladder i (!c) *ᵥ (fun z => ψ (d.join (a,z)))) b := by
    simp only [Matrix.mul_apply,Matrix.mulVec,dotProduct,conjTranspose_apply,
      Complex.star_def,pack,ladder,Matrix.of_apply,apply_ite (starRingEnd ℂ),map_one,map_zero]
    apply Finset.sum_congr rfl
    intro j _
    split <;> simp
  rw [he,ladder_apply,Bool.not_not]
  cases c <;> simp

theorem act_zl (i : I) : d.Acting (spinZ (d.l i)) (spinZ i) 1 := by
  intro ψ
  have h := (d.act_l i true).mul (d.act_l i false) ψ
  simp only [conjTranspose_one,mul_one] at h
  change d.pack (hop (d.l i) (d.l i) *ᵥ ψ) = hop i i * d.pack ψ at h
  simp only [spinZ,sub_mulVec,smul_mulVec,one_mulVec,Matrix.sub_mul,smul_mul,
    one_mul,conjTranspose_one,mul_one]
  rw [← h]
  rfl

theorem act_zr (i : I) : d.Acting (spinZ (d.r i)) 1 (-spinZ i) := by
  intro ψ
  have h := (d.act_r i true).mul (d.act_r i false) ψ
  rw [Bool.not_true,Bool.not_false,eq_sub_of_add_eq (anti_commute i)] at h
  simp only [one_mul,conjTranspose_sub,conjTranspose_one,hop_adj,Matrix.mul_sub,
    mul_one] at h
  change d.pack (hop (d.r i) (d.r i) *ᵥ ψ) = d.pack ψ - d.pack ψ * hop i i at h
  rw [spinZ,sub_mulVec,smul_mulVec,one_mulVec]
  have hp : d.pack ((hop (d.r i) (d.r i) *ᵥ ψ) - ((1/2:ℝ):ℂ) • ψ) =
      d.pack (hop (d.r i) (d.r i) *ᵥ ψ) - ((1/2:ℝ):ℂ) • d.pack ψ := rfl
  rw [hp,h,conjTranspose_neg,spin_adjoint,spinZ,one_mul,Matrix.mul_neg,Matrix.mul_sub,
    Matrix.mul_smul,Matrix.mul_one]
  ext a b
  simp only [Matrix.sub_apply,Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul]
  push_cast
  ring

theorem act_hl (i j : I) : d.Acting (hop (d.l i) (d.l j)) (hop i j) 1 := by
  simpa only [hop,one_mul] using (d.act_l i true).mul (d.act_l j false)

theorem act_hr {i j : I} (h : i ≠ j) : d.Acting (hop (d.r i) (d.r j)) 1 (hop j i) := by
  simpa only [hop,one_mul,Bool.not_true,Bool.not_false,ladder_commute h false true]
    using (d.act_r i true).mul (d.act_r j false)

theorem act_zzl (i j : I) :
    d.Acting (spinZ (d.l i) * spinZ (d.l j)) (spinZ i * spinZ j) 1 := by
  simpa only [one_mul] using (d.act_zl i).mul (d.act_zl j)

theorem act_zzr (i j : I) :
    d.Acting (spinZ (d.r i) * spinZ (d.r j)) 1 (spinZ i * spinZ j) := by
  simpa only [one_mul,neg_mul_neg] using (d.act_zr i).mul (d.act_zr j)

end Cut

end XY.Square.Mirror
