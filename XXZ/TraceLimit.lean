module

public import XXZ.Collective

/-!
# A window bound for all weak limits of low-energy ladder overlaps
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Selection

open Switch XY.Square.Dynamic Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {t K μ : ℝ} {p : ℕ → Box t K μ} {m : ∀ i, Table (Site (p i).L)}

variable {κ : Type} [Fintype κ] {η : State} {C z r : ℝ}
open Real


theorem strip_part {x C z f : ℝ} (hx : 0 < x) (hc : 0 < C)
    (h : |(√(x*C))⁻¹ * (x*z)| ≤ √(√(x^2*f))) :
    |z| ≤ √C * √(√f) := by
  rw [abs_mul,abs_of_pos (by positivity : 0 < (√(x*C))⁻¹),abs_mul,abs_of_pos hx,
    inv_mul_le_iff₀ (by positivity),sqrt_mul (sq_nonneg x),sqrt_sq hx.le,sqrt_mul hx.le,
    sqrt_mul hx.le] at h
  apply le_of_mul_le_mul_left _ hx
  refine h.trans_eq ?_
  rw [mul_mul_mul_comm,mul_self_sqrt hx.le]

theorem Series.trace [Nonempty κ] (a : Series t K μ η) (ht : 0 < t)
    (f : κ ↪ Cell) (b : Bool) (u : ∀ i, κ → Wave (Site (a.p i).L))
    (hc : 0 < C) (hn : ∀ i j, mass (u i j) ≤ C)
    (he : ∀ j, Tendsto (fun i => (ev (u i j) (a.p i).H).re) atTop (𝓝 0))
    (hg : ∀ j, Tendsto (fun i => grasp (a.p i) f b (u i) j) atTop (𝓝 z)) :
    |z| ≤ √C * √(√(window η (univ.map f) + 1/(Fintype.card κ : ℝ))) := by
  have hf := installed_flow a u (fun i => part_ok hc (hn i)) he
  have hw := ((continuous_window (univ.map f)).tendsto η).comp a.tends
  have ha := ((tendsto_finsetSum univ fun j _ => hg j).const_mul (part κ C)).abs
  have hb := (((hw.add_const (1/(Fintype.card κ : ℝ))).const_mul
    ((Fintype.card κ : ℝ)^2)).sqrt.sqrt).add (hf.faults_zero ht f b).sqrt
  have hd := le_of_tendsto_of_tendsto ha hb (by
    filter_upwards [a.grows.eventually (project_eventually_injective f)] with i hi
    exact (a.p i).trace_ineq f hi b (u i) hc (hn i))
  simp only [sum_const,card_univ,nsmul_eq_mul,sqrt_zero,add_zero,part] at hd
  exact strip_part (by positivity) hc hd

theorem Series.lim_trace (a : Series t K μ η)
    (h : ∀ L, |z| ≤ √C * √(√(window η (univ.map (liftSite L)) + 1/volume L))) :
    |z| ≤ √C * √(√(condensate η)) := by
  have hl := ((condensate_limit a.ti).add
    ((tendsto_const_nhds (x := (1:ℝ))).div_atTop volume_atTop)).sqrt.sqrt.const_mul (√C)
  rw [add_zero] at hl
  exact ge_of_tendsto hl (Eventually.of_forall h)


end XY.Square.Selection
