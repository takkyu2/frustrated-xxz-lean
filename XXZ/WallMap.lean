module

public import XXZ.WallSymmetry

/-!
# A contraction on the invariant extensive ball
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls

open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator symmDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem reduce (A B C : Mat ι) (hc : Commute A B) (hw : Commute B C) :
    changeBase (A+B) C = changeBase A C := by
  rw [changeBase,changeBase,Matrix.exp_add_of_commute _ _ hc,neg_add_rev,
    Matrix.exp_add_of_commute _ _ hc.symm.neg_left.neg_right,
    mul_assoc _ _ C,hw.exp_left.eq,← mul_assoc,← mul_assoc, mul_assoc _ (exp B),cancel,mul_one]

theorem close_move (D : ι → Index ι) (v : Coeff ι) (e : ι) :
    move D v e = changeBase (locals v (near D e)) (flip D e) := by
  have he : field v = locals v (near D e) + locals v (near D e)ᶜ :=
    (Finset.sum_add_sum_compl (near D e) _).symm
  rw [move,he,reduce _ _ _ (locals_comm _ _ _ _) (localize _ _ _)]

structure Tame (D : ι → Index ι) (v : Coeff ι) : Prop where
  inv : Invariant D v
  cap : amount v ≤ (Fintype.card ι : ℝ)/32

variable {D : ι → Index ι} {u v : Coeff ι} {a : ℝ}

theorem Tame.cost (hv : Tame D v) (hr : Regular D) (e : ι) :
    ‖move D v e‖ ≤ 2 := by
  rw [close_move]
  exact Walls.cost (small_local hr hv.inv hv.cap e) (flip_le _ _)

theorem Tame.bounds (hr : Regular D) (hu : Tame D u) (hv : Tame D v) (e : ι) :
    ‖move D u e - move D v e‖ ≤ 4 * loadAt (u-v) D e := by
  rw [close_move,close_move]
  refine (cost_diff (small_local hr hu.inv hu.cap e) (small_local hr hv.inv hv.cap e)
    (locals_comm _ _ _ _) (flip_le _ _)).trans ?_
  rw [← locals_sub]
  exact mul_le_mul_of_nonneg_left (load_norm _ _ _) (by norm_num)

theorem total_row (a : ℝ) (M : ι → Mat ι) :
    amount (fun F => (a:ℂ) * ∑ e, M e ∅ F) ≤ |a| * ∑ e, ‖M e‖ := by
  simp only [amount,norm_mul,Complex.norm_real,Real.norm_eq_abs,← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  refine (sum_le_sum (fun F _ => norm_sum_le _ _)).trans ?_
  rw [sum_comm]
  exact sum_le_sum fun e _ => row_le (M e) _

theorem maps (hr : Regular D) (ha : |a| ≤ 1/64) (hv : Tame D v) :
    Tame D (update D a v) := by
  refine ⟨preserved _ hv.inv,(total_row a (move D v)).trans ?_⟩
  refine (mul_le_mul ha (sum_le_sum (fun e _ => hv.cost hr e)) (by positivity)
    (by norm_num)).trans ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  linarith

theorem shrinks (hr : Regular D) (ha : |a| ≤ 1/64) (hu : Tame D u) (hv : Tame D v) :
    amount (update D a u - update D a v) ≤ 1/2 * amount (u-v) := by
  have ht := total_row a (fun e => move D u e - move D v e)
  simp only [Matrix.sub_apply,sum_sub_distrib,mul_sub] at ht
  refine ht.trans ?_
  have hb := sum_le_sum (s := univ) (fun e _ => Tame.bounds hr hu hv e)
  rw [← Finset.mul_sum] at hb
  refine (mul_le_mul ha hb (by positivity) (by norm_num)).trans ?_
  linarith [load_amount hr (u-v)]

end XY.Square.Walls
