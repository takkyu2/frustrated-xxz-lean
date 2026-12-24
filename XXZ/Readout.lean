module

public import XXZ.Coins

/-!
# Joint independent readouts and their square-root amplitudes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Selection

open Switch XY.Square.Dynamic Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

open Real
variable {n : ℕ} {x y : ℝ}
variable {κ : Type} [Fintype κ] {d e : κ → ℝ} {w ε : ℝ}

namespace Coins


abbrev Outcome (κ : Type) (n : ℕ) := κ → Fin n → Bool

def amp (d : κ → ℝ) (α : Outcome κ n) : ℝ := ∏ j, ∏ i, √(prob (d j) (α j i))

theorem amp_sq (hd : ∀ j, |d j| ≤ 1) (α : Outcome κ n) :
    (amp d α)^2 = ∏ j, pm (d j) (α j) := by
  rw [amp,← prod_pow]
  apply prod_congr rfl
  intro j _
  rw [← prod_pow]
  exact prod_congr rfl fun i _ => sq_sqrt (le_trans (by norm_num) (prob_bounds (hd j) _).1)

theorem amp_one (hd : ∀ j, |d j| ≤ 1) (n : ℕ) :
    ∑ α : Outcome κ n, (amp d α)^2 = 1 := by
  simp_rw [amp_sq hd]
  rw [← Fintype.prod_sum (κ := fun _ : κ => Fin n → Bool) (fun j => pm (d j))]
  simp [pm_sum]

theorem amp_marginal (hd : ∀ j, |d j| ≤ 1) (j : κ) (F : (Fin n → Bool) → ℝ) :
    ∑ α : Outcome κ n, (amp d α)^2 * F (α j) = ∑ v, pm (d j) v * F v := by
  let f := fun k v => pm (d k) v * if j = k then F v else 1
  have hh (α : Outcome κ n) : (amp d α)^2 * F (α j) = ∏ k, f k (α k) := by
    simp only [amp_sq hd,f,prod_mul_distrib,Fintype.prod_ite_eq]
  simp_rw [hh]
  rw [← Fintype.prod_sum (κ := fun _ : κ => Fin n → Bool) f]
  rw [prod_eq_single_of_mem j (mem_univ j)]
  · simp [f]
  · intro k _ hk
    simp [f,Ne.symm hk,pm_sum]

theorem amp_mean (hd : ∀ j, |d j| ≤ 1) (hn : 0 < n) (j : κ) :
    ∑ α : Outcome κ n, (amp d α)^2 * out (α j) = d j :=
  (amp_marginal hd j out).trans (out_first _ hn)

theorem amp_moment (hd : ∀ j, |d j| ≤ 1) (hn : 0 < n) (j : κ) :
    ∑ α : Outcome κ n, (amp d α)^2 * (out (α j))^2 ≤ (d j)^2 + 4/n :=
  (amp_marginal hd j (fun v => (out v)^2)).trans_le (out_second _ hn)

theorem product_close {ι : Type} (s : Finset ι) {f g : ι → ℝ}
    (hw : 0 ≤ w) (hf : ∀ i, |f i| ≤ 1) (hg : ∀ i, |g i| ≤ 1)
    (he : ∀ i, w * |f i - g i| ≤ ε) :
    w * |(∏ i ∈ s, f i) - ∏ i ∈ s, g i| ≤ s.card * ε := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,
      add_mul,one_mul]
    let a := ∏ j ∈ s, f j
    let b := ∏ j ∈ s, g j
    have hb : |b| ≤ 1 := by
      unfold b; rw [abs_prod]
      exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j _ => hg j)
    rw [show f i*a-g i*b = f i*(a-b)+(f i-g i)*b by ring]
    refine (mul_le_mul_of_nonneg_left (abs_add_le ..) hw).trans ?_
    rw [abs_mul,abs_mul,mul_add]
    exact add_le_add ((mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (abs_nonneg _) (hf i)) hw).trans ih)
      ((mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) hb) hw).trans (he i))

theorem coin_close (hx : |x| ≤ 1) (hy : |y| ≤ 1) (b : Bool) :
    |√(prob x b) - √(prob y b)| ≤ |x-y| := by
  have hx' := (prob_bounds hx b).1
  have hy' := (prob_bounds hy b).1
  have hh : 1 ≤ √(prob x b) + √(prob y b) :=
    (by norm_num : (1:ℝ) ≤ 1/2 + 1/2).trans
      (add_le_add (le_sqrt_of_sq_le (by linarith)) (le_sqrt_of_sq_le (by linarith)))
  apply le_trans (le_mul_of_one_le_right (abs_nonneg _) hh)
  rw [← abs_of_nonneg (by linarith : 0 ≤ √(prob x b) + √(prob y b)),← abs_mul,mul_comm,← sq_sub_sq,
    sq_sqrt (by linarith),sq_sqrt (by linarith),abs_le]
  cases b <;> simp only [prob,Bool.false_eq_true,ite_true,ite_false] <;>
    constructor <;> linarith only [le_abs_self (x-y),neg_le_abs (x-y)]

theorem amp_le (hd : ∀ j, |d j| ≤ 1) (α : Outcome κ n) : |amp d α| ≤ 1 := by
  rw [amp,abs_prod]
  refine prod_le_one₀ (fun _ _ => abs_nonneg _) (fun j _ => ?_)
  rw [abs_of_nonneg (prod_nonneg fun _ _ => sqrt_nonneg _)]
  exact prod_le_one₀ (fun _ _ => sqrt_nonneg _) (fun _ _ => sqrt_le_one.mpr (prob_bounds (hd j) _).2)

theorem amp_close (hd : ∀ j, |d j| ≤ 1) (he : ∀ j, |e j| ≤ 1) (hw : 0 ≤ w)
    (hz : ∀ j, w * |d j - e j| ≤ ε) (α : Outcome κ n) :
    w * |amp d α - amp e α| ≤ (Fintype.card κ:ℝ) * (n*ε) := by
  have ht {a : ℝ} (ha : |a| ≤ 1) (b) : |√(prob a b)| ≤ 1 := by
    rw [abs_of_nonneg (sqrt_nonneg _),sqrt_le_one]
    exact (prob_bounds ha b).2
  have hb {a : ℝ} (ha : |a| ≤ 1) (v : Fin n → Bool) :
      |∏ i, √(prob a (v i))| ≤ 1 := by
    rw [abs_prod]
    exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun _ _ => ht ha _)
  unfold amp
  rw [← card_univ]
  apply product_close _ hw (fun j => hb (hd j) _) (fun j => hb (he j) _)
  intro j
  conv_rhs => rw [← Fintype.card_fin n,← card_univ]
  exact product_close _ hw (fun i => ht (hd j) _) (fun i => ht (he j) _)
    (fun _ => (mul_le_mul_of_nonneg_left (coin_close (hd j) (he j) _) hw).trans (hz j))

end Coins

end XY.Square.Selection
