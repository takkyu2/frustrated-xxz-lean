module

public import XXZ.FacetHalves

/-!
# The symmetric two-site generator with the correct scalar term
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Facet

open Finset Matrix NormedSpace Mirror
open scoped Matrix.Norms.Operator

variable {t K h β a c C ρ : ℝ} {L R : ℕ}

variable {X I : Type} [Fintype X] [Fintype I] {d : Cut X I} {A B F G : Op X} {P Q : Op I}

def zz (x y : X) := spinZ x * spinZ y

def link (t K : ℝ) (x y : X) :=
  t • (hop x y + hop y x) + K • ((1/4:ℝ) • (1:Op X) - zz x y)

theorem zz_rev (x y : X) : zz x y = zz y x := by
  simp only [zz,spinZ,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,smul_sub]
  rw [occupation_commute x y]
  abel

theorem link_rev (t K : ℝ) (x y : X) : link t K x y = link t K y x := by
  rw [link,link,zz_rev,add_comm (hop x y)]

theorem rotate_hop (e : Edge L) : Walls.rotate e = hop e.1 (tip e) + hop (tip e) e.1 := by
  rw [← hop_adj e.1 (tip e)]
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext σ
  rw [Walls.rotate_mv,exchange_action (show e.1 ≠ tip e from neighbor_ne _ _ _)]
  simp [Walls.switch]

theorem direct_z (e : Edge L) :
    (1/4:ℝ) • (1:Op (Site L)) - zz e.1 (tip e) = (1/2:ℝ) • Crown.direct e := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext σ
  simp only [zz,spinZ,Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,sub_mulVec,smul_mulVec,one_mulVec,Pi.sub_apply,Pi.smul_apply,
    occupation_action,number_action,Crown.direct,mulVec_diagonal,Walls.mem_walls,
    Complex.real_smul,smul_eq_mul]
  cases σ e.1 <;> cases σ (tip e) <;> norm_num <;> ring

theorem link_total (t K : ℝ) (L : ℕ) : Crown.evolution t K L =
    ∑ b, ∑ x, link t K x (x + project L (step b)) := by
  rw [Crown.evolution,Fintype.sum_prod_type]
  have he (e : Edge L) : (∑ b : Bool, ((Crown.rate t K (e,b):ℝ):ℂ) • Crown.stamp (e,b)) =
      link t K e.1 (tip e) := by
    rw [link,← rotate_hop,direct_z,Fintype.sum_bool]
    simp only [Crown.rate,Crown.stamp,Bool.false_eq_true,ite_false,ite_true,Complex.coe_smul,
      add_zero,sub_smul,smul_add,smul_smul,show K*(1/2)=K/2 by ring]
    abel
  simp_rw [he]
  rw [Fintype.sum_prod_type,sum_comm]
  rfl

end XY.Square.Facet
