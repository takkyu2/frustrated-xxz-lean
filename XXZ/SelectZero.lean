module

public import XXZ.NoAtom

/-!
# Polynomial trial vectors converging to the residual weight
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Spectral

open Polynomial Finset

variable {a b c d r M R ε : ℝ} {p q : P} {L : Form}

variable {N : Form} {T : Average} {f g : Curve} {v : ℝ}


theorem Extends.size_bound (h : Extends N T) (n : ℕ) (p : P) :
    N (p^2) ≤ 2*(N 1 + T (test (low n - model p))) := by
  rw [← h.agrees,← h.one,← map_add,← smul_eq_mul (2:ℝ),← map_smul]
  refine h.mono (Modest.poly _) (((Modest.const 1).add
    ((low_modest n).sub (Modest.poly _)).cost).scale _) ?_
  intro x hx
  rw [eval_pow]
  change (p.eval x)^2 ≤ 2*(1 + (1+x)*(low n x-p.eval x)^2)
  have hu := low_unit n hx
  have he : (low n x)^2 ≤ 1 := by nlinarith
  linarith only [he,mul_nonneg hx (sq_nonneg (low n x-p.eval x)),sq_nonneg (2*low n x-p.eval x)]

theorem small_of_sq {f g : ℕ → ℝ} (h : ∀ n, (f n)^2 ≤ g n) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto f atTop (𝓝 0) := by
  apply squeeze_zero_norm (fun n => ?_) (show Tendsto (fun n => Real.sqrt (g n)) _ (𝓝 0) by
    simpa using hg.sqrt)
  rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (h n)

theorem Realizes.select (h : Realizes N L T) (hn : Positive N) :
    ∃ p : ℕ → P, (∀ n, N ((p n)^2) ≤ 2*(N 1 + 1)) ∧
      Tendsto (fun n => N (X*(p n)^2)) atTop (𝓝 0) ∧
      Tendsto (fun n => T (low n) - N (p n)) atTop (𝓝 0) := by
  let u (n : ℕ) := 1/((n:ℝ)+1)
  have ht : Tendsto u atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun n => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 1)) tendsto_natCast_atTop_atTop)
  choose p hp using fun n => (h.fit_low n).2 (u n) (by unfold u; positivity)
  refine ⟨p,fun n => ?_,?_,?_⟩
  · apply (h.ext.size_bound n (p n)).trans
    have hu : u n ≤ 1 := by unfold u; rw [div_le_iff₀ (by positivity)]; simp
    linarith only [(hp n).trans hu]
  · refine squeeze_zero (fun n => hn.sx _) (fun n => (h.ext.transfer (low_modest n) (p n)).trans
      (mul_le_mul_of_nonneg_left (add_le_add_right (hp n) _) (by norm_num : 0 ≤ (2:ℝ)))) ?_
    simpa only [zero_add,mul_zero] using (h.ext.low_zero.add ht).const_mul 2
  apply small_of_sq (g := fun n => (N 1+1)*u n) _ (by simpa using ht.const_mul (N 1+1))
  intro n
  have he := h.ext.square_bound ((low_modest n).sub (Modest.poly (p n)))
  rw [map_sub,h.ext.agrees] at he
  exact he.trans (mul_le_mul_of_nonneg_left (hp n) (add_nonneg h.ext.nn zero_le_one))

end XY.Square.Spectral
