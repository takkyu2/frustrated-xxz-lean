module

public import XXZ.WallMap

/-!
# An exact conjugation formula and the energy of the empty wall configuration
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls

open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator symmDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem linear {A B : Mat ι} (h : Commute (A*B-B*A) A) :
    changeBase A B = B + (A*B-B*A) := by
  let C := A*B-B*A
  let f (z : ℂ) := exp (z • A) * B * exp (z • -A) - z • C
  have hd (z : ℂ) : HasDerivAt f 0 z := by
    have he := ((hasDerivAt_exp_smul_const A z).mul_const B).fun_mul
      (hasDerivAt_exp_smul_const' (-A) z)
    have hh : exp (z • A) * C * exp (z • -A) = C := by
      rw [← (h.smul_right z).exp_right.eq,mul_assoc,smul_neg,cancel,mul_one]
    have ht : HasDerivAt (fun u : ℂ => u • C) C z := by
      simpa using! (hasDerivAt_id' z).smul_const C
    have hder := he.sub ht
    have hzero : exp (z • A) * A * B * exp (z • -A) +
        exp (z • A) * B * (-A * exp (z • -A)) - C = 0 := by
      apply sub_eq_zero.mpr
      apply Eq.trans _ hh
      unfold C
      noncomm_ring
    erw [hzero] at hder
    exact hder
  have he := is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt)
    (fun z => (hd z).deriv) 1 0
  simp only [f,one_smul,zero_smul,exp_zero,one_mul,mul_one,sub_zero] at he
  exact sub_eq_iff_eq_add.mp he

def wallH (D : ι → Index ι) (h t : ℝ) : Mat ι :=
  (h:ℂ) • size ι - (t:ℂ) • ∑ e, flip D e

def shifted (D : ι → Index ι) (h t : ℝ) (v : Coeff ι) :=
  changeBase (field v) (wallH D h t)

theorem shifted_eq (D : ι → Index ι) (h t : ℝ) (v : Coeff ι) :
    shifted D h t v =
      (h:ℂ) • (size ι + ∑ F, (if F = ∅ then (0:ℂ) else v F) • create F) -
      (t:ℂ) • ∑ e, move D v e := by
  have he := linear (comm_twice v)
  rw [comm_size] at he
  rw [← he]
  simp only [shifted,changeBase,wallH,move,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,
    Finset.mul_sum,Finset.sum_mul]

theorem vacuum {D : ι → Index ι} {h t : ℝ} {v : Coeff ι}
    (hh : 0 < h) (hf : update D (t/h) v = v) (F : Index ι) :
    shifted D h t v ∅ F = if F = ∅ then -(h:ℂ) * v ∅ else 0 := by
  have he := congrFun hf F
  simp only [update,Complex.ofReal_div] at he
  have ha : (t:ℂ) * ∑ e, move D v e ∅ F = h * v F := by
    rw [← he]
    have hn : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    field_simp
  rw [shifted_eq]
  simp only [Matrix.sub_apply,Matrix.smul_apply,Matrix.add_apply,size,diagonal_apply,
    card_empty,Nat.cast_zero,ite_self,zero_add,Matrix.sum_apply,create,of_apply,
    empty_union,smul_eq_mul,ha]
  by_cases hF : F = ∅ <;> simp [hF]

end XY.Square.Walls
