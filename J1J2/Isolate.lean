module

public import J1J2.Fold

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Mirror Matrix
open scoped ComplexOrder


variable {X : Type} [Fintype X] {x y : X} {R : Subalgebra ℂ (Op X)}

/-- Read off both off-diagonal entries at x, eliminating the x factor.
In particular it annihilates the entire longitudinal interaction. -/
def isolate (x : X) (b : Bool) : Op X →ₗ[ℂ] Op X where
  toFun A := ladder x (!b) * (ladder x b * A * ladder x b) +
    (ladder x b * A * ladder x b) * ladder x (!b)
  map_add' := by
    intro A B
    simp only [Matrix.mul_add,Matrix.add_mul]
    abel
  map_smul' := by
    intro c A
    simp only [RingHom.id_apply,Matrix.mul_smul,smul_mul,smul_add]

theorem isolate_mem (h : Knows R x) (b : Bool) {A : Op X} (ha : A ∈ R) :
    isolate x b A ∈ R :=
  let hm := R.mul_mem (R.mul_mem (h b) ha) (h b)
  R.add_mem (R.mul_mem (h (!b)) hm) (R.mul_mem hm (h (!b)))

theorem anti_ladder (x : X) (b : Bool) :
    ladder x (!b) * ladder x b + ladder x b * ladder x (!b) = 1 := by
  cases b
  · rw [add_comm]; exact anti_commute x
  exact anti_commute x

theorem triple (x : X) (b : Bool) :
    ladder x b * ladder x (!b) * ladder x b = ladder x b := by
  have h := congrArg (ladder x b * ·) (anti_ladder x b)
  rwa [Matrix.mul_add,← Matrix.mul_assoc,← Matrix.mul_assoc,ladder_nilpotent,zero_mul,
    add_zero,mul_one] at h

theorem isolate_free (x : X) (b : Bool) {A : Op X}
    (h : Commute (ladder x b) A) : isolate x b A = 0 := by
  have hz : ladder x b * A * ladder x b = 0 := by
    rw [h.eq,Matrix.mul_assoc,ladder_nilpotent,Matrix.mul_zero]
  simp only [isolate,LinearMap.coe_mk,AddHom.coe_mk,hz,Matrix.mul_zero,Matrix.zero_mul,zero_add]

theorem isolate_prod (x : X) (b : Bool) (A B : Op X)
    (h : ∀ c, Commute (ladder x c) B) :
    isolate x b (A * B) = isolate x b A * B := by
  simp only [isolate,LinearMap.coe_mk,AddHom.coe_mk,Matrix.add_mul,Matrix.mul_assoc,
    (h b).symm.eq,((h b).symm.mul_right (h (!b)).symm).eq]

theorem isolate_ladder (x : X) (b : Bool) :
    isolate x b (ladder x (!b)) = 1 := by
  simp only [isolate,LinearMap.coe_mk,AddHom.coe_mk,triple,anti_ladder]

theorem isolate_Z (x : X) (b : Bool) :
    isolate x b (spinZ x) = 0 := by
  have h : ladder x b * spinZ x * ladder x b = 0 := by
    cases b
    · simp only [spinZ,hop,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,smul_mul,
        mul_one,Matrix.mul_assoc,ladder_nilpotent,Matrix.mul_zero,smul_zero,sub_zero]
    simp only [spinZ,hop,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,smul_mul,
      mul_one,← Matrix.mul_assoc,ladder_nilpotent,Matrix.zero_mul,smul_zero,sub_zero]
  simp only [isolate,LinearMap.coe_mk,AddHom.coe_mk,h,Matrix.mul_zero,Matrix.zero_mul,add_zero]

theorem ladder_commutes_z (hn : x ≠ y) (b : Bool) : Commute (ladder x b) (spinZ y) := by
  rw [spinZ,hop]
  exact ((show Commute (ladder x b) (ladder y true) from ladder_commute hn _ _).mul_right
    (ladder_commute hn _ _)).sub_right ((Commute.one_right _).smul_right _)

theorem isolate_edge (hn : x ≠ y) (t K : ℝ) (b : Bool) :
    isolate x b (edgeH t K x y) = (-(t:ℂ)) • ladder y b := by
  have hx : ∀ a c, Commute (ladder x a) (ladder y c) := fun _ _ => ladder_commute hn _ _
  rw [edgeH_eq,map_add,map_smul,map_add,map_smul,isolate_prod _ _ _ _ (ladder_commutes_z hn),
    isolate_Z,Matrix.zero_mul,smul_zero,add_zero,hop,hop,ladder_commute hn.symm,
    isolate_prod _ _ _ _ (fun c => hx c _),isolate_prod _ _ _ _ (fun c => hx c _)]
  have h0 := isolate_free x b (Commute.refl (ladder x b))
  have h1 := isolate_ladder x b
  cases b <;> simp_all only [Bool.not_true,Bool.not_false,one_mul,zero_mul,zero_add,add_zero]

theorem isolate_off {z : X} (hx : x ≠ y) (hz : x ≠ z) (t K : ℝ) (b : Bool) :
    isolate x b (edgeH t K y z) = 0 := by
  apply isolate_free
  rw [edgeH_eq,hop,hop]
  have h1 : ∀ c, Commute (ladder x b) (ladder y c) := fun _ => ladder_commute hx _ _
  have h2 : ∀ c, Commute (ladder x b) (ladder z c) := fun _ => ladder_commute hz _ _
  exact ((((h1 true).mul_right (h2 false)).add_right
    ((h2 true).mul_right (h1 false))).smul_right _).add_right
    (((ladder_commutes_z hx b).mul_right (ladder_commutes_z hz b)).smul_right _)

end FrustratedXXZ
