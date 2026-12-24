module

public import XXZ.OverlapPos
public import XXZ.Exponential

/-!
# Variational bound for arbitrary diagonal perturbations admitting centered paths
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Upper


open NormedSpace Finset

variable {X : Type} [Fintype X] {φ : Wave X} {H : Op X} {C : ℝ}

theorem visible (ha : H.IsHermitian)
    (h : ∀ β : ℝ, 0 < β → ‖ev φ (exp ((β:ℂ) • H))‖ ≤ Real.exp (β*C))
    (i : Config X) (hi : br (mode ha i) φ ≠ 0) : ha.eigenvalues i ≤ C := by
  by_contra! hj
  have he (β : ℝ) (hb : 0 < β) :
      ‖br (mode ha i) φ‖^2 ≤ Real.exp (-(β*(ha.eigenvalues i - C))) := by
    have hu := (Complex.re_le_norm _).trans (h β hb)
    rw [resolve_exp ha,resolve_ev] at hu
    rw [show -(β*(ha.eigenvalues i - C)) = β*C - β*ha.eigenvalues i by ring,Real.exp_sub,
      le_div_iff₀ (Real.exp_pos _)]
    exact (single_le_sum (fun j _ => by positivity) (mem_univ i)).trans hu
  have ht := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const (sub_pos.mpr hj))
  have hv : ‖br (mode ha i) φ‖^2 ≤ 0 :=
    ge_of_tendsto ht (by filter_upwards [eventually_gt_atTop (0:ℝ)] with β hb using he β hb)
  exact (show 0 < ‖br (mode ha i) φ‖^2 by positivity).not_ge hv

theorem spectral_bound (ha : H.IsHermitian)
    (h : ∀ β : ℝ, 0 < β → ‖ev φ (exp ((β:ℂ) • H))‖ ≤ Real.exp (β*C))
    (hm : ∀ v, (ev v H).re ≤ (ev (modulus v) H).re)
    (hp : ∀ v, mass v = 1 → br φ (modulus v) ≠ 0) (v : Wave X) :
    (ev v H).re ≤ C * mass v := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ ha.eigenvalues univ_nonempty
  let w := modulus (mode ha i)
  have hw : mass w = 1 := (mass_modulus _).trans (mode_unit ha i)
  have hh : ha.eigenvalues i ≤ (ev w H).re := (mode_energy ha i).symm.trans_le (hm _)
  have he : ha.eigenvalues i ≤ C := by
    by_contra! hn
    have ho : ∃ j, br (mode ha j) φ ≠ 0 ∧ br (mode ha j) w ≠ 0 := by
      by_contra! hx
      apply hp _ (mode_unit ha i)
      rw [br_modes ha]
      apply sum_eq_zero
      intro j _
      by_cases hj : br (mode ha j) φ = 0
      · simp [hj]
      exact mul_eq_zero_of_right _ (hx j hj)
    obtain ⟨j,hj,hk⟩ := ho
    have hu := (visible ha h j hj).trans_lt hn
    have ht : 0 < ∑ k, ‖br (mode ha k) w‖^2 * (ha.eigenvalues i - ha.eigenvalues k) :=
      sum_pos' (fun k h => mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hi k h)))
        ⟨j,mem_univ _,mul_pos (by positivity) (sub_pos.mpr hu)⟩
    simp only [mul_sub,sum_sub_distrib,← sum_mul,← mass_modes ha,hw,one_mul,← cost_modes ha] at ht
    exact hh.not_gt (sub_pos.mp ht)
  rw [cost_modes ha,mass_modes ha v,mul_comm,sum_mul]
  exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_left ((hi j hj).trans he) (sq_nonneg _)

variable {t K μ h E : ℝ} {L : ℕ} {ψ : Wave (Site L)}

theorem source_compare (ht : 0 ≤ t) (hh : 0 < h) (hg : FieldGround t K μ h E L ψ)
    {V : Op (Site L)} (ha : V.IsHermitian)
    (hd : ∀ v, (ev v V).re = (ev (modulus v) V).re)
    (hs : ∀ β : ℝ, 0 < β → ‖ev (modulus ψ) (exp ((β:ℂ) • (V - gapOp t K μ h E L)))‖ ≤
      Real.exp (β*C)) (v : Wave (Site L)) :
    (ev v V).re ≤ (ev v (gapOp t K μ h E L)).re + C * mass v := by
  have hm (w : Wave (Site L)) :
      (ev w (V-gapOp t K μ h E L)).re ≤ (ev (modulus w) (V-gapOp t K μ h E L)).re := by
    rw [ev_sub,ev_sub,Complex.sub_re,Complex.sub_re,hd w,gap_energy,gap_energy,mass_modulus]
    exact sub_le_sub le_rfl (sub_le_sub (sub_le_sub (energy_modulus ht _ _ _ _)
      (mul_le_mul_of_nonneg_left (transverse_modulus _) hh.le)) le_rfl)
  have he := spectral_bound (ha.sub (gap_hermitian ..)) hs hm (overlap_nonzero ht hh hg) v
  rw [ev_sub,Complex.sub_re] at he
  linarith only [he]

end XY.Square.Upper
