module

public import XXZ.WallSource
public import XXZ.WallNorm

/-!
# Extensive and local coefficient bounds from transitivity
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls

open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator symmDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def Action (D : ι → Index ι) (p : Equiv.Perm ι) : Prop :=
  ∀ e, p.finsetCongr (D e) = D (p e)

structure Regular (D : ι → Index ι) : Prop where
  degree : ∀ f, (univ.filter fun e => f ∈ reach D e).card ≤ 8
  transit : ∀ e f, ∃ p : Equiv.Perm ι, Action D p ∧ p e = f

def Invariant (D : ι → Index ι) (v : Coeff ι) : Prop :=
  ∀ p : Equiv.Perm ι, Action D p → ∀ F, v (p.finsetCongr F) = v F

def amount (v : Coeff ι) := ∑ F, ‖v F‖

def loadAt (v : Coeff ι) (D : ι → Index ι) (e : ι) :=
  ∑ F ∈ near D e, ‖v F / (F.card : ℂ)‖

theorem load_norm (v : Coeff ι) (D : ι → Index ι) (e : ι) :
    ‖locals v (near D e)‖ ≤ loadAt v D e := by
  refine (norm_sum_le _ _).trans (sum_le_sum (fun F _ => ?_))
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (create_le _)

theorem load_amount {D : ι → Index ι} (hr : Regular D) (v : Coeff ι) :
    ∑ e, loadAt v D e ≤ 8 * amount v := by
  simp only [amount,loadAt,near,sum_filter]
  rw [sum_comm,Finset.mul_sum]
  apply sum_le_sum
  intro F _
  rw [← sum_filter,sum_const,nsmul_eq_mul,norm_div,Complex.norm_natCast]
  have hd : ((hits D F).card:ℝ) ≤ 8 * F.card := by exact_mod_cast degree hr.degree F
  refine (mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ ‖v F‖ / (F.card : ℝ))).trans ?_
  by_cases h : F.card = 0
  · simp [h]
  · field_simp
    exact le_rfl

theorem load_constant {D : ι → Index ι} (hr : Regular D) {v : Coeff ι} (hi : Invariant D v)
    (e f : ι) : loadAt v D e = loadAt v D f := by
  obtain ⟨p,hp,rfl⟩ := hr.transit e f
  simp only [loadAt,near,sum_filter]
  apply Fintype.sum_equiv p.finsetCongr
  intro F
  have hd : Disjoint (p.finsetCongr F) (reach D (p e)) ↔ Disjoint F (reach D e) := by
    rw [reach,reach,← hp e]
    simp [Equiv.finsetCongr_apply]
  simp only [hd,hi p hp F]
  simp [Equiv.finsetCongr_apply]

theorem small_local {D : ι → Index ι} (hr : Regular D) {v : Coeff ι} (hi : Invariant D v)
    (hb : amount v ≤ (Fintype.card ι : ℝ) / 32) (e : ι) :
    ‖locals v (near D e)‖ ≤ 1/4 := by
  have hn := load_amount hr v
  simp_rw [fun f => load_constant hr hi f e] at hn
  rw [sum_const,card_univ,nsmul_eq_mul] at hn
  have : Nonempty ι := ⟨e⟩
  exact (load_norm v D e).trans
    (le_of_mul_le_mul_left (by linarith : (Fintype.card ι:ℝ)*loadAt v D e ≤ _ * (1/4))
       (by positivity))

end XY.Square.Walls
