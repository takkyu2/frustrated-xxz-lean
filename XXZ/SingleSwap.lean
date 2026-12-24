module

public import XXZ.Debts

/-!
# Comparison at a single edge with the full cost of the fitted potential
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Selection

open Switch XY.Square.Dynamic Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {t K μ ε δ : ℝ} {p : Box t K μ} {m : Table (Site p.L)}

theorem local_gain (ht : 0 < t) (hm : m ∈ ensembles (Site p.L))
    (he : ε ∈ Set.Icc (0:ℝ) 1) (y : Site p.L) (a : Bool) :
    Switch.score t K μ (Switch.blend ε (Diag.prob m) (edge p.L y a)) (edge p.L y a) -
      amount t K μ m (edge p.L y a) ≤
      debt p m + 2*p.ε*ε + 24 * Switch.scale t K μ * ε := by
  let q := Switch.blend ε (Diag.prob m) (edge p.L y a)
  let c := Switch.score t K μ q (edge p.L y a) - amount t K μ m (edge p.L y a)
  let d := 3 * Switch.scale t K μ * ε
  have hr := ensemble_family hm
  have hd : 0 ≤ d := mul_nonneg (mul_nonneg (by norm_num) (Switch.scale_nonneg ..)) he.1
  have hq : Switch.ProbLaw q := (Switch.prob_law hm).blend he _
  have hf (z : Site p.L) (b) : Switch.gains c a {y} z b - Switch.taxes d a {y} z b ≤
      amount t K μ (root q) (edge p.L z b) - amount t K μ m (edge p.L z b) := by
    rw [← Switch.score_root hq]
    by_cases hx : z ∈ ({y} : Finset _) ∧ b = a
    · have hn : 0 ≤ Switch.taxes d a {y} z b := mul_nonneg hd
        (sum_nonneg fun _ _ => contact_nonneg ..)
      rw [Switch.gains,ite_eq_left hx]
      exact (sub_le_self _ hn).trans_eq (by rw [mem_singleton.mp hx.1,hx.2])
    rw [Switch.gains,ite_eq_right hx,Switch.taxes,sum_singleton]
    have hl := Switch.contact_loss (Switch.prob_law hm) he ht K μ (edge p.L y a) (edge p.L z b)
    unfold q d
    linarith only [hl,amount_le hr ht K μ (edge p.L z b)]
  have hh := sum_le_sum (s := univ) fun z _ => sum_le_sum (s := univ) fun b _ => hf z b
  simp only [Finset.sum_sub_distrib,Switch.gains_sum,Switch.taxes_sum,amount_sum,card_singleton,Nat.cast_one,
    one_mul] at hh
  have hu := charge_blend (p := p) hm he (edge p.L y a)
  change total _ _ _ _ m - total _ _ _ _ (root q) ≤ _ at hu
  change c ≤ _
  unfold d at hh
  linarith only [hh,hu]

theorem local_angle (ht : 0 < t) (hm : m ∈ ensembles (Site p.L)) (y : Site p.L) (a : Bool) :
    Switch.dist (Diag.prob m) (edge p.L y a) - align m (edge p.L y a) ≤ debt p m / t := by
  apply (le_div_iff₀' ht).mpr
  rw [← Switch.score_eq (ensemble_family hm) t K μ]
  have he := local_gain (p := p) ht hm (Set.left_mem_Icc.mpr zero_le_one) y a
  have hb (f : Bool ↪ Site p.L) : Switch.blend 0 (Diag.prob m) f = Diag.prob m := by
    funext σ
    simp [Switch.blend]
  simpa only [hb,mul_zero,add_zero] using he

theorem local_profit (ht : 0 < t) (hm : m ∈ ensembles (Site p.L))
    (he : ε ∈ Set.Icc (0:ℝ) 1) (y : Site p.L) (a : Bool) :
    Switch.profit ε (Diag.prob m) (edge p.L y a) ≤
      (debt p m + 2*p.ε + 26 * Switch.scale t K μ * ε) / t := by
  have hf := blend_fee (Switch.prob_law hm) he t K μ (edge p.L y a) (edge p.L y a)
  have hh := amount_le (ensemble_family hm) ht K μ (edge p.L y a)
  have hg := local_gain (p := p) ht hm he y a
  have hx := mul_le_mul_of_nonneg_left he.2 (p.field.le.trans p.bound)
  unfold Switch.score at hg hh
  rw [le_div_iff₀' ht,Switch.profit]
  linarith only [hg,hh,hf,hx]

end XY.Square.Selection
