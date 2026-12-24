module

public import XXZ.Pools

/-!
# A nonzero stationary density gradient forces an extensive conditional contrast
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Selection

open Switch XY.Square.Dynamic Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

open Pulse Expansion Real
variable {t K μ : ℝ} {η : State} {A B : Spot} {q : Box t K μ}
variable {X : Type} [Fintype X] {κ : Type} [Fintype κ] {ε C z : ℝ}

variable {a : Series t K μ η} {F : ℕ → Spot}
variable {ι : Type} [Fintype ι] {u : κ → Waves a} {r : ℝ}

open Coins
variable {D : ℝ}
variable {s : Scale κ C}

variable {L : ℕ} {g : Site L → Waves a} {l : Scale (Site L) C}
variable {h E : ℝ} {x : Cell} {b : Bool}

def occupationGap (l : Scale (Site L) C) (g : Site L → Waves a) (b : Bool)
    (p : ℕ × ℕ) (α : Outputs l p) (j : Site L) :=
  XY.pair (pureMoments (tests l g p α)) (tile a L p j) (tile a L p j) -
    XY.pair (pureMoments (tests l g p α)) (tile a L p (j + project L (step b)))
      (tile a L p (j + project L (step b)))

def payment (l : Scale (Site L) C) (g : Site L → Waves a) (b : Bool) (r : ℝ)
    (p : ℕ × ℕ) (j : Site L) :=
  ∑ α, placed l g b r p α j * occupationGap l g b p α j

theorem Bundle.pay_limit (hg : Bundle a g C) (l : Scale (Site L) C) (r : ℝ)
    (hj : ∀ j, Shadow a (Pulse.jump x (x+step b)) (basePt L x j) C (g j)) :
    Tendsto (fun p => ∑ j, payment l g b r p j) iter
      (𝓝 ((volume L-(L+3:ℝ))* (r * residue t K μ (Pulse.jump x (x+step b)) η))) := by
  have he (d : ℝ) : (∑ j, if seam L j b then (0:ℝ) else d) = (volume L-(L+3:ℝ))*d := by
    have ht (j) : (if seam L j b then (0:ℝ) else d) = d - if seam L j b then d else 0 := by
      split <;> simp
    simp only [ht,sum_sub_distrib,seam_sum,sum_const,card_univ,nsmul_eq_mul,volume,sub_mul]
  rw [← he]
  refine tendsto_finsetSum _ fun j _ => (hg.jump_delta l r _ (hj j)).congr fun p => ?_
  by_cases he : seam L j b
  · simp [he,payment,placed]
  simp only [payment,occupationGap,placed,ite_eq_right he,tile,Function.comp_apply,reading,
    mul_sub,Finset.mul_sum,sum_sub_distrib,mul_assoc]

theorem price_element {m y : ℝ} (h : |y| ≤ m+m) (w : ℝ) :
    w*y ≤ |y| + w^2*m := by
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  nlinarith [mul_nonneg (sq_nonneg (|w|-1)) (abs_nonneg y),
    mul_le_mul_of_nonneg_left h (sq_nonneg w),abs_nonneg y,
    show |w|^2*|y| = w^2*|y| by rw [sq_abs]]

theorem Bundle.pay_bound (hg : Bundle a g C) (l : Scale (Site L) C) (b : Bool) (r : ℝ)
    (p : ℕ × ℕ) :
    (∑ j, payment l g b r p j) ≤
      (∑ α, ∑ j, |occupationGap l g b p α j|) + volume L * (r^2*(8*C)) := by
  have he : volume L * (r^2*(8*C)) = ∑ _j : Site L, r^2*(8*C) := by simp [volume]
  rw [he,sum_comm (f := fun α j => |occupationGap l g b p α j|),← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  apply le_trans _ (add_le_add le_rfl (hg.placed_cost l b r p j))
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro α _
  apply price_element
  exact (abs_sub ..).trans (add_le_add ((Complex.abs_re_le_norm _).trans (moment_bound ..))
    ((Complex.abs_re_le_norm _).trans (moment_bound ..)))

theorem Bundle.pays (hg : Bundle a g C) (l : Scale (Site L) C) (r : ℝ)
    (hj : ∀ j, Shadow a (Pulse.jump x (x+step b)) (basePt L x j) C (g j))
    (h : D * volume L + volume L * (r^2*(8*C)) <
      (volume L-(L+3:ℝ))* (r * residue t K μ (Pulse.jump x (x+step b)) η)) :
    ∀ᶠ p in iter, tiled l g L p ∈ Pays L b D := by
  filter_upwards [(a.grows.comp iter_i).eventually (project_eventually_injective (liftSite L)),
    (hg.pay_limit l r hj).eventually (lt_mem_nhds h)] with p hp hi
  exact pays_of_family _ (hg.tests_unit l p) (tile a L p) hp
    (le_of_add_le_add_right ((le_of_lt hi).trans (hg.pay_bound l b r p)))

end XY.Square.Selection
