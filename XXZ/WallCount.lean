module

public import XXZ.WallBits

/-!
# Exact wall costs and the charge imbalance
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls

open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator symmDiff

variable {L : ℕ} {K h t μ b : ℝ} {σ τ : Config (Site L)} {ψ : Wave (Site L)}

def double (σ : Config (Site L)) (e : Edge L) : ℝ :=
  if σ e.1 ∧ σ (tip e) then 1 else 0

def charge (σ : Config (Site L)) (e : Edge L) : ℝ :=
  (deltaBit (σ e.1):ℝ) + deltaBit (σ (tip e)) - 1

theorem charges (σ : Config (Site L)) :
    ∑ e, charge σ e = 4*((countBits σ:ℝ)-volume L/2) := by
  have he (d : Bool) :
      ∑ i : Site L, (deltaBit (σ (i+project L (step d))):ℝ) = (countBits σ : ℝ) := by
    rw [countBits,Int.cast_sum]
    exact Equiv.sum_comp (Equiv.addRight _) (fun x => (deltaBit (σ x):ℝ))
  rw [Fintype.sum_prod_type,sum_comm]
  simp only [charge,tip,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,he,
    Fintype.card_bool,Nat.cast_ofNat,volume,countBits,Int.cast_sum]
  ring

theorem wall_number (σ : Config (Site L)) :
    ((walls σ).card:ℝ) = ∑ e, |charge σ e| := by
  rw [walls,← sum_boole]
  apply sum_congr rfl
  intro e _
  unfold charge
  cases σ e.1 <;> cases σ (tip e) <;> norm_num [deltaBit]

theorem charge_le (σ : Config (Site L)) :
    4 * |(countBits σ:ℝ) - volume L/2| ≤ (walls σ).card := by
  rw [← abs_of_pos (show (0:ℝ) < 4 by norm_num),← abs_mul,← charges,wall_number]
  exact abs_sum_le_sum_abs _ _

theorem wall_cost (σ : Config (Site L)) :
    ((walls σ).card:ℝ) = 2 * ∑ e, double σ e - 4*((countBits σ:ℝ) - volume L/2) := by
  rw [wall_number,← charges,Finset.mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  unfold charge double
  cases σ e.1 <;> cases σ (tip e) <;> norm_num [deltaBit]

end XY.Square.Walls
