module

public import XXZ.HighPass

/-!
# Monotone cutoff with a quantitative bound for the weighted residue
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Spectral

open Polynomial Finset

variable {a b c d r M R ε : ℝ} {p q : P} {L : Form}

variable {N : Form} {T : Average} {f g : Curve} {v : ℝ}


theorem jump_unit (hx : 0 ≤ a) : 0 ≤ jump a ∧ jump a ≤ 1 := by
  rw [jump,div_le_iff₀ (by positivity)]
  exact ⟨by positivity,by nlinarith [sq_nonneg (a-1)]⟩

theorem high_unit (n : ℕ) (hx : 0 ≤ a) : 0 ≤ high n a ∧ high n a ≤ 1 := by
  induction n with
  | zero => exact jump_unit hx
  | succ n ih => rw [high_succ]; exact jump_unit ih.1

theorem high_mono (hx : 0 ≤ a) : Monotone (fun n => high n a) := by
  apply monotone_nat_of_le_succ
  intro n
  obtain ⟨hb,hc⟩ := high_unit n hx
  rw [high_succ,jump,le_div_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (show (high n a)^2+1 ≤ 2 by nlinarith) hb |>.trans_eq
    (mul_comm _ _)

theorem high_gain (n : ℕ) (hx : 0 ≤ a) :
    2^n*a*(1-high n a) ≤ (1+a^2)*high n a := by
  induction n with
  | zero =>
    rw [high,jump,add_comm 1,mul_div_cancel₀ _ (by positivity)]
    norm_num
    nlinarith [show 0 ≤ 2*a/(a^2+1) by positivity]
  | succ n ih =>
    rw [high_succ,jump,pow_succ]
    obtain ⟨hb,hc⟩ := high_unit n hx
    have hs : (high n a)^2+1 > 0 := by positivity
    field_simp
    linarith only [ih,mul_le_mul_of_nonneg_left (show (high n a)^2 ≤ high n a by nlinarith)
      (show 0 ≤ 2^n*a by positivity)]

def low (n : ℕ) : Curve := 1 - high n

theorem low_modest (n : ℕ) : Modest (low n) :=
  (Modest.const 1).sub (high_bank n).modest

theorem low_unit (n : ℕ) (hx : 0 ≤ a) : 0 ≤ low n a ∧ low n a ≤ 1 := by
  change 0 ≤ 1-high n a ∧ 1-high n a ≤ 1
  exact ⟨sub_nonneg.mpr (high_unit n hx).2,sub_le_self _ (high_unit n hx).1⟩

theorem low_weight (n : ℕ) (hx : 0 ≤ a) :
    2^n * (a * (low n a)^2) ≤ 1+a^2 := by
  have hl := low_unit n hx
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_left (show (low n a)^2 ≤ low n a by nlinarith)
    (by positivity : 0 ≤ 2^n*a)).trans ((high_gain n hx).trans
      (mul_le_of_le_one_right (by positivity) (high_unit n hx).2))

theorem Extends.low_bounds (h : Extends N T) (n : ℕ) :
    0 ≤ T (low n) ∧ T (low n) ≤ N 1 :=
  ⟨h.nonneg _ (low_modest n) (fun _ hx => (low_unit n hx).1),
    (h.mono (low_modest n) (Modest.const 1) (fun _ hx => (low_unit n hx).2)).trans_eq h.one⟩

theorem Extends.decreases (h : Extends N T) : Antitone (fun n => T (low n)) := by
  intro n m hnm
  exact h.mono (low_modest m) (low_modest n)
    (fun _ hx => sub_le_sub_left (high_mono hx hnm) _)

def weighted (f : Curve) : Curve := fun x => x*(f x)^2

theorem Modest.weightCost (h : Modest f) : Modest (weighted f) := by
  have hh : Modest id := by simpa using! Modest.poly X
  rw [show weighted f = id * (f*f) by funext x; simp [weighted,pow_two]]
  exact hh.mul (h.mul h)

theorem Extends.low_zero (h : Extends N T) :
    Tendsto (fun n => T (weighted (low n))) atTop (𝓝 0) := by
  have hp : Tendsto (fun n : ℕ => N (1+X^2)/2^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  refine squeeze_zero (fun n => h.nonneg _ (low_modest n).weightCost
    (fun x hx => by unfold weighted; positivity)) (fun n => ?_) hp
  rw [le_div_iff₀' (by positivity),← smul_eq_mul,← map_smul,← h.agrees]
  exact h.mono ((low_modest n).weightCost.scale _) (Modest.poly _) (fun x hx => by
    rw [eval_add,eval_one,eval_pow,eval_X]
    exact low_weight n hx)

end XY.Square.Spectral
