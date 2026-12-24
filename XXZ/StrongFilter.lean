module

public import XXZ.SelectZero

/-!
# Strong approximation of a stationary vector by local polynomial filters
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Spectral

open Polynomial Finset


variable {a b c d r M R ε : ℝ} {p q : P} {L N : Form} {T : Average}

theorem Extends.near_size (h : Extends N T) (n : ℕ) (p : P) :
    N (p^2) ≤ 2*(T (low n) + T (test (low n - model p))) := by
  rw [← h.agrees,← map_add,← smul_eq_mul (2:ℝ),← map_smul]
  refine h.mono (Modest.poly _) (((low_modest n).add
    ((low_modest n).sub (Modest.poly _)).cost).scale _) ?_
  intro x hx
  rw [eval_pow]
  change (p.eval x)^2 ≤ 2*(low n x + (1+x)*(low n x-p.eval x)^2)
  have hu := low_unit n hx
  have he : (low n x)^2 ≤ low n x := by nlinarith
  linarith only [he,mul_nonneg hx (sq_nonneg (low n x-p.eval x)),sq_nonneg (2*low n x-p.eval x)]

theorem Extends.near_diff (h : Extends N T) {n k : ℕ} (hk : k ≤ n) (p q : P) :
    N ((p-q)^2) ≤ 3*(T (low k)-T (low n) +
      (T (test (low n-model p)) + T (test (low k-model q)))) := by
  rw [← h.agrees,← map_sub,← map_add,← map_add,← smul_eq_mul (3:ℝ),← map_smul]
  refine h.mono (Modest.poly _) ((((low_modest k).sub (low_modest n)).add
    (((low_modest n).sub (Modest.poly _)).cost.add
      ((low_modest k).sub (Modest.poly _)).cost)).scale _) ?_
  intro x hx
  rw [eval_pow,eval_sub]
  change (p.eval x-q.eval x)^2 ≤ 3*(low k x - low n x +
      ((1+x)*(low n x-p.eval x)^2 + (1+x)*(low k x-q.eval x)^2))
  have hu : 0 ≤ low k x-low n x := sub_nonneg.mpr (sub_le_sub_left (high_mono hx hk) _)
  have hv : low k x-low n x ≤ 1 :=
    (sub_le_self _ (low_unit n hx).1).trans (low_unit k hx).2
  have he := mul_le_mul_of_nonneg_left hv hu
  linarith only [he,mul_nonneg hx (sq_nonneg (low n x-p.eval x)),
    mul_nonneg hx (sq_nonneg (low k x-q.eval x)),
    sq_nonneg ((p.eval x-low n x)-(low n x-low k x)),
    sq_nonneg ((low n x-low k x)-(low k x-q.eval x)),
    sq_nonneg ((low k x-q.eval x)-(p.eval x-low n x))]

theorem Realizes.strong (h : Realizes N L T) (hn : Positive N)
    (hz : Tendsto (fun n => T (low n)) atTop (𝓝 r)) :
    ∃ p : ℕ → P, Tendsto (fun n => N (p n)) atTop (𝓝 r) ∧
      Tendsto (fun n => N (X*(p n)^2)) atTop (𝓝 0) ∧
      (∀ C, 2*r < C → ∀ᶠ n in atTop, N ((p n)^2) < C) ∧
      (∀ ε : ℝ, 0 < ε → ∃ k, ∀ᶠ n in atTop, N ((p n-p k)^2) < ε) := by
  let u (n : ℕ) := 1/((n:ℝ)+1)
  have ht : Tendsto u atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose p hp using fun n => (h.fit_low n).2 (u n) (by unfold u; positivity)
  refine ⟨p,?_,?_,?_,?_⟩
  · have hh : Tendsto (fun n => T (low n) - N (p n)) atTop (𝓝 0) := by
      apply small_of_sq (g := fun n => (N 1+1)*u n) _ (by simpa using ht.const_mul (N 1+1))
      intro n
      have he := h.ext.square_bound ((low_modest n).sub (Modest.poly (p n)))
      rw [map_sub,h.ext.agrees] at he
      exact he.trans (mul_le_mul_of_nonneg_left (hp n) (add_nonneg h.ext.nn zero_le_one))
    simpa only [sub_sub_cancel,sub_zero] using hz.sub hh
  · refine squeeze_zero (fun n => hn.sx _) (fun n => (h.ext.transfer (low_modest n) (p n)).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right (hp n) _) (by norm_num : 0 ≤ (2:ℝ)))) ?_
    simpa only [zero_add,mul_zero] using (h.ext.low_zero.add ht).const_mul 2
  · intro C hc
    have hu := (hz.add ht).const_mul 2
    rw [add_zero] at hu
    filter_upwards [hu.eventually (gt_mem_nhds hc)] with n nh
    exact (h.ext.near_size n _).trans_lt (lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (add_le_add_right (hp n) _) (by norm_num : 0 ≤ (2:ℝ))) nh)
  intro ε he
  have ha := ((hz.sub_const r).add ht).const_mul 3
  rw [sub_self,add_zero,mul_zero] at ha
  obtain ⟨k,hk⟩ := (ha.eventually (gt_mem_nhds he)).exists
  have hb := (((hz.const_sub (T (low k))).add (ht.add_const (u k))).const_mul 3)
  rw [zero_add] at hb
  refine ⟨k,?_⟩
  filter_upwards [eventually_ge_atTop k,hb.eventually (gt_mem_nhds hk)] with n nk nh
  apply (h.ext.near_diff nk _ _).trans_lt
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (add_le_add_right (add_le_add (hp n) (hp k)) _) (by norm_num : 0 ≤ (3:ℝ))) nh


end XY.Square.Spectral
