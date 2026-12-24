module

public import XXZ.WallShift
public import XXZ.WallFixed

/-!
# An extensive diagonal bound resolved by the number of walls
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls

open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator symmDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {D : ι → Index ι} {h t : ℝ} {v : Coeff ι}

def level (h : ℝ) (v : Coeff ι) : ℂ := -(h:ℂ) * v ∅

def rest (D : ι → Index ι) (h t : ℝ) (v : Coeff ι) :=
  shifted D h t v - (h:ℂ) • size ι - level h v • (1 : Mat ι)

theorem rest_zero (hh : 0 < h) (hf : update D (t/h) v = v) (F : Index ι) :
    rest D h t v ∅ F = 0 := by
  simp only [rest,Matrix.sub_apply,vacuum hh hf,Matrix.smul_apply,Matrix.one_apply,size,level,
    diagonal_apply,card_empty,Nat.cast_zero,ite_self,smul_zero,sub_zero]
  by_cases he : F = ∅
  · subst F; simp
  · simp [he,Ne.symm he]

theorem rest_comm (D : ι → Index ι) (h t : ℝ) (v : Coeff ι) (F : Index ι) :
    create F * rest D h t v - rest D h t v * create F =
      -(t:ℂ) • ∑ e, (create F * move D v e - move D v e * create F) := by
  have hc : Commute (create F) (∑ G, (if G = ∅ then (0:ℂ) else v G) • create G) :=
    Commute.sum_right _ _ _ fun G _ => (cr_comm F G).smul_right _
  rw [rest,shifted_eq,smul_add,sub_right_comm (_ + _),add_sub_cancel_left]
  simp only [mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,one_mul,mul_one,hc.eq,
    neg_smul,smul_sub,sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul]
  abel

theorem zero_far (D : ι → Index ι) (v : Coeff ι) (F : Index ι) (e : ι)
    (hf : Disjoint F (reach D e)) :
    create F * move D v e - move D v e * create F = 0 := by
  have hc := comm_create v F
  exact sub_eq_zero.mpr (((hc.exp_right.mul_right (cr_fl D e hf)).mul_right
    hc.neg_right.exp_right).eq)

theorem rest_norm (hr : Regular D) (ht : 0 < t) (hv : Tame D v) (F : Index ι) (h : ℝ) :
    ‖create F * rest D h t v - rest D h t v * create F‖ ≤ 32*t*F.card := by
  rw [rest_comm,norm_smul,norm_neg,Complex.norm_real,Real.norm_of_nonneg ht.le]
  have hb (e : ι) :
      ‖create F * move D v e - move D v e * create F‖ ≤ if ¬Disjoint F (reach D e) then 4 else 0 := by
    by_cases hf : Disjoint F (reach D e)
    · simp [hf,zero_far D v F e hf]
    rw [ite_eq_left hf]
    have hm := hv.cost hr e
    have he := create_le F
    refine (norm_sub_le _ _).trans ((add_le_add
      ((norm_mul_le _ _).trans (mul_le_mul he hm (norm_nonneg _) zero_le_one))
      ((norm_mul_le _ _).trans (mul_le_mul hm he (norm_nonneg _) (by norm_num)))).trans ?_)
    norm_num
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum (fun e _ => hb e)))
    ht.le).trans ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  have hd : ((hits D F).card:ℝ) ≤ 8 * F.card := by exact_mod_cast degree hr.degree F
  change t * (((hits D F).card:ℝ) * 4) ≤ _
  nlinarith

theorem row_rest (hr : Regular D) (ht : 0 < t) (hh : 0 < h)
    (hv : Tame D v) (hf : update D (t/h) v = v) (F : Index ι) :
    ∑ G, ‖rest D h t v F G‖ ≤ 32*t*F.card := by
  have he := (row_le _ ∅).trans (rest_norm hr ht hv F h)
  refine le_trans (le_of_eq ?_) he
  apply sum_congr rfl
  intro G _
  rw [Matrix.sub_apply,cr_mul,Matrix.mul_apply]
  simp [rest_zero hh hf]

end XY.Square.Walls
