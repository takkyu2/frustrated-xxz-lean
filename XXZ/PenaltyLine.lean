module

public import XXZ.Penalty

/-!
# The tangent field is a finite sum of translated cylinder projections
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Selection

open Switch XY.Square.Dynamic Matrix Finset
open scoped Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {L : ℕ} {m n : Table (Site L)} {ω η : State}
  {t K μ h E δ : ℝ} {S : Finset (Word Cell)} {ψ : Wave (Site L)}

def slopeAt (δ : ℝ) (ω η : State) (w : Word Cell) :=
  2 * δ * ((η (cyl w)).re - (ω (cyl w)).re)

def linear (t K μ h δ : ℝ) (S : Finset (Word Cell)) (ω η ξ : State) :=
  bare t K μ h ξ + ∑ w ∈ S, slopeAt δ ω η w * (ξ (cyl w)).re

theorem quad (t K μ h δ : ℝ) (S : Finset (Word Cell)) (ω η ξ : State) (s : ℝ) :
    fit t K μ h δ S ω ((1-s) • η + s • ξ) - fit t K μ h δ S ω η =
      s * (linear t K μ h δ S ω η ξ - linear t K μ h δ S ω η η + s * δ * penalty S η ξ) := by
  simp only [fit,linear,bare_mix,penalty,Pi.add_apply,Pi.smul_apply,Complex.add_re,Complex.smul_re,
    smul_eq_mul]
  rw [add_sub_add_comm,add_sub_add_comm,add_assoc,mul_add,show
    (1-s) * bare t K μ h η + s * bare t K μ h ξ - bare t K μ h η =
      s * (bare t K μ h ξ - bare t K μ h η) by ring]
  congr 1
  simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by unfold slopeAt; ring

theorem FitsBox.line (hm : FitsBox t K μ h δ S ω m) (hn : n ∈ ensembles (Site L)) :
    linear t K μ h δ S ω (image m) (image m) ≤ linear t K μ h δ S ω (image m) (image n) := by
  let f := linear t K μ h δ S ω (image m)
  have hz : Tendsto (fun s : ℝ => s) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hl := ((hz.mul_const δ).mul_const (penalty S (image m) (image n))).const_add
    (f (image n) - f (image m))
  simp only [zero_mul,add_zero] at hl
  apply sub_nonneg.mp
  apply ge_of_tendsto hl
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with s hs
  have hmix : (1-s) • m + s • n ∈ ensembles (Site L) :=
    (show Convex ℝ (ensembles (Site L)) from convex_closedConvexHull) hm.1 hn (sub_nonneg.mpr hs.2) hs.1.le (sub_add_cancel _ _)
  have hh := sub_nonneg.mpr (hm.2 _ hmix)
  rw [image_mix,quad] at hh
  exact nonneg_of_mul_nonneg_right hh hs.1

def tally (L : ℕ) (w : Word Cell) : Config (Site L) → ℝ := fun σ =>
  ∑ x, Switch.select (relabel (shiftMap L x) w) σ

def cost (δ : ℝ) (S : Finset (Word Cell)) (ω η : State) (L : ℕ) (σ : Config (Site L)) :=
  ∑ w ∈ S, slopeAt δ ω η w * tally L w σ

theorem tally_mean (hm : Rep m) (w : Word Cell) :
    Diag.mean m (tally L w) = volume L * (image m (cyl w)).re := by
  rw [image_word]
  have hr (g : Site L → ℂ) : (block L g).re = block L (fun i => (g i).re) := by
    simp [block]
  rw [hr,block_formula,mul_div_cancel₀ _ (volume_pos L).ne']
  unfold tally
  rw [Diag.mean_sum]
  simp only [cyl_relabel,cyl_eval hm]
  rfl

theorem cost_mean (hm : Rep m) (δ : ℝ) (S : Finset (Word Cell)) (ω η : State) :
    Diag.mean m (cost δ S ω η L) =
      volume L * ∑ w ∈ S, slopeAt δ ω η w * (image m (cyl w)).re := by
  unfold cost Diag.mean
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [mul_left_comm,← tally_mean hm w]
  simp only [Diag.mean,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

end XY.Square.Selection
