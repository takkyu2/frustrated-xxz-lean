module

public import XXZ.ActiveWeight

/-!
# Exact compensation of the nearest-neighbour static costs
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Iso

variable {t K μ a b c v x C : ℝ} {ω η ξ : State}
  {V U : State → ℝ} {F : ℕ → State → ℝ}
  {A B : Spot} {d : Bool} {i j k : Cell}

open Expansion

theorem occ_dot (h : Minimizes t K μ ω) (i j : Cell) :
    dot t K μ ω (occ i) (occ j) = joint ω i j := by
  have he : star (occ i) = occ i := (occ_drive i).adj
  rw [dot,he,occ,occ,letter_eq,letter_eq,letter_eq,letter_eq,
    ← atWord_cat,← atWord_cat,← atWord_cat,read_chain h]
  rfl

theorem jump_size (h : Minimizes t K μ ω) (i j : Cell) :
    size t K μ ω (jump i j) = 2*rho ω - 2*joint ω i j := by
  simp only [size,jump,dot_sub,dot_diff,occ_dot h,joint_diag h.1,joint_symm h.1.1 j i]
  ring

def toll (t K μ : ℝ) (i : Cell) (d : Bool) (ω : State) :=
  residue t K μ (diff false i (i+step d)) ω - residue t K μ (mate i (i+step d)) ω -
    4 * residue t K μ (jump i (i+step d)) ω

def bill (t K μ : ℝ) (i : Cell) (ω : State) := ∑ d, toll t K μ i d ω

def credit (t K μ : ℝ) (i : Cell) (d : Bool) (ω : State) :=
  live t K μ (mate i (i+step d)) ω + 4 * live t K μ (jump i (i+step d)) ω

theorem credit_test (t K μ : ℝ) (i : Cell) (d : Bool) : Can t K μ (credit t K μ i d) :=
  (positive t K μ (mate_drive ..)).add ((positive t K μ (jump_drive ..)).scale (by norm_num))

def pool (t K μ : ℝ) (i : Cell) (ω : State) :=
  (∑ d, credit t K μ i d ω) + (-densityEnergy (-4) (2*(-4)) (-16) ω + 0)

theorem pool_test (t K μ : ℝ) (i : Cell) : Can t K μ (pool t K μ i) :=
  (Can.sum univ fun d _ => credit_test t K μ i d).add (Can.shift ..)

theorem credit_eq (h : Minimizes t K μ ω) (i : Cell) (d : Bool) :
    credit t K μ i d ω - live t K μ (diff false i (i+step d)) ω =
    toll t K μ i d ω + 8 * pair ω 0 (step d) + 8*rho ω - 8*joint ω 0 (step d) := by
  have he : i ≠ i + step d := fun hh => step_ne d (by symm; simpa using hh)
  have hp := pairCost_eq h he
  rw [pairCost,pair_shift h.1] at hp
  rw [credit,toll,live,live,live,jump_size h,joint_shift h.1]
  linarith only [hp,mate_eq h i (i+step d)]

theorem pool_eq (h : Minimizes t K μ ω) (i : Cell) :
    pool t K μ i ω = bill t K μ i ω + ∑ d, live t K μ (diff false i (i+step d)) ω := by
  have hh := sum_congr (s₁ := (univ : Finset Bool)) rfl (fun d _ => credit_eq h i d)
  simp only [Fintype.sum_bool,pair] at hh
  simp only [pool,densityEnergy,pairs,bill,Fintype.sum_bool,corr]
  linarith only [hh]

theorem bill_test (t K μ : ℝ) (i : Cell) : Can t K μ (bill t K μ i) := by
  apply ((pool_test t K μ i).add (Can.sum univ fun d _ =>
    negative t K μ (diff_drive false i (i+step d)))).equal
  intro ω h
  simp only [sum_neg_distrib,pool_eq h,add_neg_cancel_right]

theorem single_test (t K μ : ℝ) (i : Cell) (d : Bool) :
    Can t K μ (fun ω => live t K μ (diff false i (i+step d)) ω + bill t K μ i ω) := by
  apply ((pool_test t K μ i).add (negative t K μ (diff_drive false i (i+step (!d))))).equal
  intro ω h
  rw [pool_eq h,Fintype.sum_bool]
  cases d <;> simp only [Bool.not_true,Bool.not_false] <;> ring


end Iso

end XY.Square.Pulse
