module

public import XXZ.RadiusSq

/-!
# Quasialignment under a single flip in the ordered case
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Selection

open Switch XY.Square.Dynamic Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

open Real
variable {X ι κ : Type} [Fintype X] [Fintype ι] [Fintype κ]
variable {v : ι → Wave X} {σ τ : Config X} {m : Table X}

variable {t K μ : ℝ} {η : State} {a : Series t K μ η} {C z r : ℝ}


theorem fault_leak (hm : m ∈ ensembles X) (T : Equiv.Perm (Config X)) :
    ∑ σ, fault m σ (T σ) ≤ √(2 * ∑ σ, leak m σ (T σ)) := by
  have hr := ensemble_family hm
  let p := Diag.prob m
  have hh := Real.sum_sqrt_mul_sqrt_le univ
    (fun σ => Switch.travel_nonneg p T σ)
    (fun σ => mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (leak_nn hr σ (T σ)))
  rw [← mul_sum] at hh
  refine le_trans ?_ (hh.trans (mul_le_of_le_one_left (sqrt_nonneg _)
    (sqrt_le_one.mpr (Switch.travel_sum_le (Switch.prob_law hm) T))))
  apply le_of_eq
  refine sum_congr rfl fun σ _ => ?_
  have he : 0 ≤ Switch.travel p T σ := Switch.travel_nonneg p T σ
  change Switch.travel p T σ * √(2 * Switch.deviation m σ (T σ)) =
    √(Switch.travel p T σ) * √(2 * leak m σ (T σ))
  have hv : leak m σ (T σ) = Switch.travel p T σ * Switch.deviation m σ (T σ) :=
    (Switch.deviation_product hr _ _).symm
  rw [hv,mul_left_comm (2:ℝ),sqrt_mul he,← mul_assoc,mul_self_sqrt he]

variable {p : ℕ → Box t K μ} {n : ∀ i, Table (Site (p i).L)}

theorem Flow.hop_zero (h : Flow p n) (ht : 0 < t) (x y : Cell) :
    Tendsto (fun i => gain (n i) (hop (project (p i).L x) (project (p i).L y))) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun i => ?_) (h.fault_zero ht x y)
  rw [Real.norm_eq_abs]
  exact gain_hop (h.unit i) _ _

theorem Flow.mix_zero (h : Flow p n) (ht : 0 < t) (x : Cell) (R : ℕ) :
    Tendsto (fun i => gain (n i) (ladder (project (p i).L x) true * wide (p i).L R false))
      atTop (𝓝 0) := by
  simp only [gain_wide_mix]
  simpa only [sum_const_zero,mul_zero] using
    (tendsto_finsetSum univ fun j _ => h.hop_zero ht x (liftSite R j)).const_mul ((volume R)⁻¹)

theorem Flow.gram_zero (h : Flow p n) (ht : 0 < t) :
    Tendsto (fun j => gain (n j.2) ((wide (p j.2).L j.1 false)ᴴ * wide (p j.2).L j.1 false))
      iter (𝓝 0) := by
  refine tendsto_iter ?_ tendsto_const_nhds
  intro R
  simp only [gain_wide_gram]
  simpa only [sum_const_zero,mul_zero] using
    (tendsto_finsetSum univ fun j _ => h.mix_zero ht (liftSite R j) R).const_mul ((volume R)⁻¹)

def SmallRadius (p : ℕ → Box t K μ) (n : ∀ i, Table (Site (p i).L)) (z : ℝ) : Prop :=
  Tendsto (fun j => radiusSq (n j.2) (shiftWide (p j.2).L j.1 false z)) iter (𝓝 0)

theorem Flow.root_small (h : Flow p n) (ht : 0 < t) (hz : 0 ≤ z) (he : SmallRadius p n z) :
    SmallRadius p (fun i => Switch.root (Diag.prob (n i))) z := by
  unfold SmallRadius at he ⊢
  have hv := he.add (h.gram_zero ht)
  rw [add_zero] at hv
  exact squeeze_zero (fun j => radius_nn (ensemble_family (Switch.root_mem (h.prob j.2))) _)
    (fun j => radius_root (h.unit j.2) hz _) hv

theorem Flow.flip_zero (h : Flow p n) (ht : 0 < t) (hz : 0 < z) (he : SmallRadius p n z)
    (x : Cell) :
    Tendsto (fun i => ∑ σ, fault (n i) σ (flipPerm (project (p i).L x) σ)) atTop (𝓝 0) := by
  have hh := h.root_small ht hz.le he
  unfold SmallRadius at hh he
  have hm : Tendsto (fun j => gain (n j.2) (ladder (project (p j.2).L x) true *
      wide (p j.2).L j.1 false)) iter (𝓝 0) :=
    tendsto_iter (fun R => h.mix_zero ht x R) tendsto_const_nhds
  have hb := hm.add (hh.sqrt.add he.sqrt)
  rw [sqrt_zero,add_zero,add_zero] at hb
  have hv : Tendsto (fun j => z * gain (n j.2) (ladder (project (p j.2).L x) true))
      iter (𝓝 0) := by
    refine squeeze_zero (fun j => mul_nonneg hz.le (gain_nn (h.unit j.2) _ _)) ?_ hb
    intro j
    exact gain_test (h.unit j.2) _ (wide (p j.2).L j.1 false) z
  have hs := (hv.const_mul z⁻¹).const_mul 2
  simp only [inv_mul_cancel_left₀ hz.ne',mul_zero,← fun i => gain_x (h.unit i) (project (p i).L x) true,
    fun i => gain_flip (h.unit i) (project (p i).L x)] at hs
  have hl := (hs.const_mul 2).sqrt
  rw [mul_zero,sqrt_zero] at hl
  have hi : Tendsto (fun j => ∑ σ, fault (n j.2) σ (flipPerm (project (p j.2).L x) σ)) iter (𝓝 0) :=
    squeeze_zero (fun _ => sum_nonneg fun _ _ => fault_nn ..)
      (fun j => fault_leak (h.unit j.2) _) hl
  exact tendsto_def.mpr fun s hs => ((iter_in.mp (tendsto_def.mp hi s hs)).exists).choose_spec


end XY.Square.Selection
