module

public import XXZ.RecordLimit

/-!
# Recovering mixtures at every integer side with positive mean occupation contrast
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Selection

open Switch XY.Square.Dynamic Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

open Pulse Expansion
variable {L : ℕ} {t K μ D : ℝ} {b : Bool} {ω η ξ : State}
  {m : (L : ℕ) → Table (Site L)} {f : ℕ → ℕ}

theorem record_pools (ht : 0 < t) (hw : AlignedState t K μ η)
    (hp : 0 < (amplitude η).re) (hr : ∀ L, Record t K μ η b D L (m L)) :
    ∃ P : ∀ L, Pool L, Tendsto (fun L => image (P L).mix) atTop (𝓝 η) ∧
      ∀ L, D ≤ ∑ i, (P L).p i * contrastSize b ((P L).m i) := by
  let := TopologicalSpace.metrizableSpaceMetric State
  have hh (L : ℕ) : ∃ P : Pool L, dist (image P.mix) (image (m L)) < 1/((L:ℝ)+1) ∧
      D ≤ ∑ i, P.p i * contrastSize b (P.m i) := by
    have h := (image_cont L).tendsto (m L)
    obtain ⟨n,hn,P,he,hp⟩ := mem_closure_iff_nhds.mp (hr L).pays _
      (h (Metric.ball_mem_nhds _ (show 0 < 1/((L:ℝ)+1) by positivity)))
    subst n
    exact ⟨P,hn,hp⟩
  choose P hP he using hh
  refine ⟨P,?_,he⟩
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (half_pos he)),
    Metric.tendsto_nhds.mp (record_limit ht hw hp hr) _ (half_pos he)] with L hL hv
  exact (dist_triangle _ (image (m L)) _).trans_lt ((add_lt_add ((hP L).trans hL) hv).trans_eq
    (add_halves ε))

theorem pool_choice {F : (L : ℕ) → Table (Site L) → Prop}
    (hne : ∀ L, ∃ m, F L m)
    (ha : ∀ s : Finset (Word Cell), ∀ ε > 0, ∀ᶠ L : ℕ in atTop,
      ∃ m, F L m ∧ ∀ w ∈ s, ‖image m w - η w‖ < ε) :
    ∃ m : ∀ L, Table (Site L), (∀ L, F L (m L)) ∧
      Tendsto (fun L => image (m L)) atTop (𝓝 η) := by
  obtain ⟨g,hg⟩ := exists_surjective_nat (Word Cell)
  let A (L n : ℕ) := ∃ m, F L m ∧ ∀ j < n, ‖image m (g j) - η (g j)‖ < 1/((n:ℝ)+1)
  let r L := Nat.findGreatest (A L) L
  have hh (L) : A L (r L) := by
    obtain ⟨m,hm⟩ := hne L
    exact Nat.findGreatest_spec (Nat.zero_le _) (show A L 0 from ⟨m,hm,by simp⟩)
  have hr : Tendsto r atTop atTop := by
    refine tendsto_atTop.2 fun n => ?_
    filter_upwards [eventually_ge_atTop n,
      ha ((range n).image g) (1/((n:ℝ)+1)) (by positivity)] with L hL he
    obtain ⟨m,hm,h⟩ := he
    exact Nat.le_findGreatest hL (show A L n from
      ⟨m,hm,fun j hj => h _ (mem_image.mpr ⟨j,mem_range.mpr hj,rfl⟩)⟩)
  unfold A at hh
  choose m hm ht using hh
  refine ⟨m,hm,tendsto_pi_nhds.mpr fun w => ?_⟩
  obtain ⟨j,rfl⟩ := hg w
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [hr.eventually (eventually_gt_atTop j),
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp hr).eventually (gt_mem_nhds he)]
    with L hj hε
  rw [dist_eq_norm]
  exact (ht L j hj).trans hε

end XY.Square.Selection
