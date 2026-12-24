module

public import XXZ.Carriage

/-!
# Maximal Hellinger affinity of every finite neutral transition
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Switch

variable {X Y : Type} [Fintype X] [Fintype Y] {ω : State} {t K μ : ℝ}

theorem slice_le (f : X ↪ Y) (a : Config X) (v : Config Y → ℝ)
    (hv : ∀ σ, 0 ≤ v σ) : ∑ u, v (glue f u a) ≤ ∑ σ, v σ := by
  rw [sum_slice f]
  exact Finset.sum_le_sum fun _ _ =>
    Finset.single_le_sum (f := fun b => v (glue f _ b)) (fun _ _ => hv _) (Finset.mem_univ _)

theorem slice_affinity (p : Config Y → ℝ) (f : X ↪ Y) (a b : Config X) :
    Diag.entry (pull f (root p)) a b =
      (↑(∑ u, affinityAt p (glue f u a) (glue f u b)) : ℂ) := by
  rw [entry_pull (show Rep (root p) from rep_pure _),Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun _ _ => root_entry ..

theorem slice_dominates {m : Table Y} (hm : Rep m) (f : X ↪ Y) (a b : Config X) :
    ‖Diag.entry (pull f m) a b‖ ≤ (Diag.entry (pull f (root (Diag.prob m))) a b).re := by
  rw [entry_pull hm,slice_affinity,Complex.ofReal_re]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => entry_bound hm _ _)

theorem slice_error {m : Table Y} (hm : Rep m) (f : X ↪ Y) (a b : Config X)
    (Q : Equiv.Perm (Config Y)) (hq : ∀ u, Q (glue f u a) = glue f u b) :
    (Diag.entry (pull f (root (Diag.prob m))) a b).re -
      (Diag.entry (pull f m) a b).re ≤
      expect (travel (Diag.prob m) Q) (fun σ => deviation m σ (Q σ)) := by
  rw [slice_affinity,Complex.ofReal_re,entry_pull hm,Complex.re_sum,← Finset.sum_sub_distrib]
  refine le_trans ?_ (slice_le f a (fun σ => travel (Diag.prob m) Q σ * deviation m σ (Q σ))
    fun σ => mul_nonneg (travel_nonneg ..) (deviation_test hm Q σ).1)
  apply Finset.sum_le_sum
  intro u _
  unfold travel
  rw [deviation_product hm,hq]

def light (ω : State) (L : ℕ) : State := fun w => root (boxLaw ω L) (relabel (project L) w)

theorem travel_zero {T : PermSeq} (h : Local ω) (hw : Walk ω T) :
    Tendsto (fun L => expect (travel (boxLaw ω L) (T L))
      (fun σ => deviation (sampleBox ω L) σ (T L σ))) atTop (𝓝 0) :=
  hw.2.travel (box_prob h) (fun L => deviation_test (ensemble_family (sampleBox_mem h L)) (T L)) T

theorem exact_entry (ht : 0 < t) (h : Minimizes t K μ ω)
    (f : X ↪ Cell) (a b : Config X) (hab : countBits a = countBits b) :
    let w := relabel f (matrixWord a b)
    Tendsto (fun L => (light ω L w).re) atTop (𝓝 (ω w).re) ∧ ‖ω w‖ = (ω w).re := by
  let w := relabel f (matrixWord a b)
  obtain ⟨T,hw,hc⟩ := walk_config ht h f a b hab
  have hv := travel_zero h.1.1 hw
  have hn := tendsto_pi_nhds.mp (approx_limit h.1) w
  have hr := re_limit hn
  have hd : ∀ᶠ L in atTop, ‖approx ω L w‖ ≤ (light ω L w).re := by
    filter_upwards [project_eventually_injective f] with L hi
    simp only [approx,w,light,relabel_comp]
    exact slice_dominates (ensemble_family (sampleBox_mem h.1.1 L)) (reduction L f hi) _ _
  have hh : Tendsto (fun L => (light ω L w).re) atTop (𝓝 (ω w).re) := by
    have he := hr.add hv
    rw [add_zero] at he
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hr he (hd.mono ?_) ?_
    · exact fun L hl => (Complex.re_le_norm _).trans hl
    · filter_upwards [project_eventually_injective f,hc] with L hi hl
      rw [add_comm,← sub_le_iff_le_add]
      simp only [approx,w,light,relabel_comp]
      exact slice_error (ensemble_family (sampleBox_mem h.1.1 L)) (reduction L f hi) _ _ _ (hl hi)
  exact ⟨hh,le_antisymm (le_of_tendsto_of_tendsto hn.norm hh hd) (Complex.re_le_norm _)⟩

end Switch

end XY.Square
