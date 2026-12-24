module

public import Mathlib

/-!
# Locally bounded holomorphic families on arbitrary open subsets of the plane
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ray

open Metric

variable {ι : Type*} {s : Set ℂ} {F : ι → ℂ → ℂ} {g : ℂ → ℂ} {l : Filter ι}

def BoundedNear (l : Filter ι) (F : ι → ℂ → ℂ) (s : Set ℂ) :=
  ∀ z ∈ s, ∃ r : ℝ, 0 < r ∧ ball z r ⊆ s ∧
    ∃ C : ℝ, ∀ᶠ i in l, ∀ w ∈ ball z r, ‖F i w‖ ≤ C

theorem BoundedNear.mono {k : Filter ι} (h : BoundedNear l F s) (hk : k ≤ l) :
    BoundedNear k F s := by
  intro z hz
  obtain ⟨r,hr,hs,C,hC⟩ := h z hz
  exact ⟨r,hr,hs,C,hC.filter_mono hk⟩

theorem local_limit [l.NeBot] (h : BoundedNear l F s)
    (hd : ∀ᶠ i in l, DifferentiableOn ℂ (F i) s)
    (hg : ∀ z ∈ s, Tendsto (fun i => F i z) l (𝓝 (g z))) :
    TendstoLocallyUniformlyOn F g l s := by
  rw [tendstoLocallyUniformlyOn_iff]
  intro ε hε z hz
  obtain ⟨r,hr,hs,C,hC⟩ := h z hz
  let D := (C + C)/r
  have he : ∀ᶠ i in l, ∀ w ∈ ball z r, dist (F i w) (F i z) ≤ D * dist w z := by
    filter_upwards [hd,hC] with i hi hb
    have ha : Set.MapsTo (F i) (ball z r) (closedBall (F i z) (C+C)) := by
      intro w hw
      rw [mem_closedBall,dist_eq_norm_sub]
      exact (norm_sub_le _ _).trans (add_le_add (hb _ hw) (hb _ (mem_ball_self hr)))
    exact fun _ hw => Complex.dist_le_div_mul_dist_of_mapsTo_ball (hi.mono hs) ha hw
  have hd' : ∀ᶠ w in 𝓝 z, D * dist w z < ε/3 := by
    have hc : ContinuousAt (fun w => D * dist w z) z := by fun_prop
    exact hc.eventually (gt_mem_nhds (by simpa using (show (0:ℝ) < ε/3 by positivity)))
  refine ⟨ball z r ∩ {w | D * dist w z < ε/3}, mem_nhdsWithin_of_mem_nhds
    (inter_mem (ball_mem_nhds z hr) hd'), ?_⟩
  filter_upwards [he,(hg z hz).eventually (ball_mem_nhds _ (show 0 < ε/3 by positivity))]
    with i hi hi' w hw
  have ha := le_of_tendsto ((hg _ (hs hw.1)).dist (hg _ hz))
    (he.mono fun j hj => hj w hw.1)
  have hb := hi w hw.1
  have hc : dist (F i z) (g z) < ε/3 := hi'
  have hu : D * dist w z < ε/3 := hw.2
  linarith [dist_triangle (g w) (g z) (F i w), dist_triangle (F i w) (F i z) (g z),
    dist_comm (g z) (F i w)]

theorem normal [l.NeBot] (hs : IsOpen s) (h : BoundedNear l F s)
    (hd : ∀ᶠ i in l, DifferentiableOn ℂ (F i) s) :
    ∃ (u : Ultrafilter ι) (G : ℂ → ℂ), (u : Filter ι) ≤ l ∧ DifferentiableOn ℂ G s ∧
      ∀ z ∈ s, Tendsto (fun i => F i z) u (𝓝 (G z)) := by
  obtain ⟨u,hu⟩ := Ultrafilter.exists_le l
  have hev (z : ℂ) : ∃ w, z ∈ s → Tendsto (fun i => F i z) u (𝓝 w) := by
    by_cases hz : z ∈ s
    · obtain ⟨r,hr,_,C,hC⟩ := h z hz
      have hb : closedBall (0:ℂ) C ∈ u.map (fun i => F i z) := by
        change ∀ᶠ i in (u : Filter ι), F i z ∈ closedBall 0 C
        filter_upwards [hC.filter_mono hu] with i hi
        simpa using hi z (mem_ball_self hr)
      obtain ⟨w,_,hw⟩ := (isCompact_closedBall (0:ℂ) C).ultrafilter_le_nhds' _ hb
      exact ⟨w,fun _ => hw⟩
    exact ⟨0,fun hn => (hz hn).elim⟩
  choose G hG using hev
  exact ⟨u,G,hu,(local_limit (h.mono hu) (hd.filter_mono hu) hG).differentiableOn
    (hd.filter_mono hu) hs,hG⟩

end XY.Square.Ray
