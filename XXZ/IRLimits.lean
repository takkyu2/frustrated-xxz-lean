module

public import XXZ.Infrared
public import XXZ.Upper

/-!
# Continuity of Bragg weights along convergent nets of minimizers
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Instrument


variable {ι : Type} {l : Filter ι}
  {t K : ℝ} {ω : State} {u r : ι → ℝ} {v : ι → State}

theorem cost_tends (A : ℝ) :
    Tendsto (fun L : ℕ => A / (2*((L:ℝ)+3))) atTop (𝓝 0) := by
  refine tendsto_const_nhds.div_atTop (tendsto_atTop_mono ?_
    (tendsto_natCast_atTop_atTop (R := ℝ)))
  intro L
  linarith [Nat.cast_nonneg (α := ℝ) L]

theorem window_tendsto {T : ℕ → State → ℝ} {W : State → ℝ} {A : ι → ℝ} {B : ℝ}
    (hv : Tendsto v l (𝓝 ω)) (hA : Tendsto A l (𝓝 B))
    (hc : ∀ L, Continuous (T L)) (hw : Tendsto (fun L => T L ω) atTop (𝓝 (W ω)))
    (hl : ∀ i L, W (v i) ≤ T L (v i))
    (hu : ∀ i L, T L (v i) - W (v i) ≤ A i / (2*((L:ℝ)+3))) :
    Tendsto (fun i => W (v i)) l (𝓝 (W ω)) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun b hb => ?_⟩
  · obtain ⟨L,hL⟩ := ((hw.sub (cost_tends B)).eventually (lt_mem_nhds
      (show a < W ω - 0 by simpa using ha))).exists
    have he := ((hc L).continuousAt.tendsto.comp hv).sub (hA.div_const (2*((L:ℝ)+3)))
    filter_upwards [he.eventually (lt_mem_nhds hL)] with i hi
    exact hi.trans_le (sub_le_comm.mp (hu i L))
  · obtain ⟨L,hL⟩ := (hw.eventually (gt_mem_nhds hb)).exists
    filter_upwards [((hc L).continuousAt.tendsto.comp hv).eventually (gt_mem_nhds hL)] with i hi
    exact (hl i L).trans_lt hi

theorem pair_continuity (ht : 0 < t) (hu : Tendsto u l (𝓝 t)) (hr : Tendsto r l (𝓝 K))
    (hv : Tendsto v l (𝓝 ω)) (hm : Minimizes t K (2*K) ω)
    (hp : ∀ i, 0 < u i) (hk : ∀ i, 0 ≤ r i)
    (h : ∀ i, Minimizes (u i) (r i) (2*r i) (v i)) :
    Tendsto (fun i => condensate (v i)) l (𝓝 (condensate ω)) := by
  have he := (((hu.const_mul 2).add hr).div hu ht.ne').sqrt.const_mul 3
  refine window_tendsto (T := fun L η => window η (square L)) hv he ?_
    (condensate_limit hm.1) ?_ (fun i => pair_error (hp i) (hk i) (h i))
  · intro L
    unfold window corr
    fun_prop
  · exact fun i _ => XY.condensate_le (h i).1 Finset.univ_nonempty.map

theorem checker_continuity (hk : 0 < K) (hu : Tendsto u l (𝓝 t)) (hr : Tendsto r l (𝓝 K))
    (hv : Tendsto v l (𝓝 ω)) (hm : Minimizes t K (2*K) ω)
    (hp : ∀ i, 0 < u i) (hq : ∀ i, 0 < r i)
    (h : ∀ i, Minimizes (u i) (r i) (2*r i) (v i)) :
    Tendsto (fun i => bz (v i)) l (𝓝 (bz ω)) := by
  have he := ((hu.const_mul 4).div hr hk.ne').sqrt.const_mul 3
  refine window_tendsto (T := fun L η => checkerWindow η (square L)) hv he ?_
    (bz_limit hm.1) ?_ (fun i => checker_error (hp i).le (hq i) (h i))
  · intro L
    unfold checkerWindow checkerCorr joint corr
    fun_prop
  · exact fun i _ => bz_window (h i).1 _ Finset.univ_nonempty.map

end XY.Square.Instrument
