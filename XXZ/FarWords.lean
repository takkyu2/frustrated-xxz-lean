module

public import XXZ.PureLinks
public import XXZ.PeriodModel

/-!
# Clustering of every real-source limit for arbitrary local words
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Iso

variable {t K μ a b c v x C : ℝ} {ω η ξ : State}
  {V U : State → ℝ} {F : ℕ → State → ℝ}
  {A B : Spot} {d : Bool} {i j k : Cell}

open Selection Port

open Spectral
variable {z : ℂ} {D E : Spot}

open Upper.Generating

variable {s : Series t K μ η}

theorem far_pair (hs : ∀ i, PureField (s.p i)) (ht : 0 < t) (hk : |K| ≤ 2*t)
    (hw : AlignedState t K μ η) (a b : Cell × Bool) :
    Tendsto (fun x => ‖η ([a] ++ plane.word x [b]) - η [a] * η [b]‖) cofinite (𝓝 0) := by
  have hu := ((hw.skew ht a.1).far hw.minimum (drive false _)).comp
    (Equiv.addRight b.1).injective.tendsto_cofinite
  apply squeeze_zero (fun x => norm_nonneg _) _ hu
  intro x
  rw [← show η (plane.word x [b]) = η [b] from hw.minimum.1.2 x [b]]
  exact pair_control hs ht hk hw.minimum a (x+b.1,b.2)

theorem links_far (h : TI ω) (hp : ∀ a b : Cell × Bool, Tendsto (fun x => ‖ω ([a] ++ plane.word x [b]) - ω [a]*ω [b]‖) cofinite (𝓝 0)) (w v : Word Cell) :
    Tendsto (fun x => links (doubled false w) (doubled true v) (twin ω x)) cofinite (𝓝 0) := by
  let f := fun x a b => ‖twin ω x [a,b] - twin ω x [a]*twin ω x [b]‖
  have hh (a) (ha : a ∈ (doubled false w).toFinset)
      (b) (hb : b ∈ (doubled true v).toFinset) :
      Tendsto (fun x => f x a b) cofinite (𝓝 0) := by
    obtain ⟨z,rfl⟩ := exists_side ha
    obtain ⟨u,rfl⟩ := exists_side hb
    have he (x) : f x ((z.1,false),z.2) ((u.1,true),u.2) =
        ‖ω ([z] ++ plane.word x [u]) - ω [z]*ω [u]‖ := split_distance h [z] [u] x
    simp_rw [he]
    exact hp z u
  have he := tendsto_finsetSum _ (fun a ha => tendsto_finsetSum _ (hh a ha))
  simp only [sum_const_zero] at he
  unfold links
  exact he

theorem top_clusters (ht : 0 < t) (hk : |K| ≤ 2*t) (hw : Minimizes t K μ ω)
    (hm : transverse ω = M t K μ) : Clusters ω := by
  obtain ⟨s,hs⟩ := source_series ht hk hw hm
  have h := hw.1
  have hp := far_pair hs ht hk (at_top_aligned ht hk hw hm)
  intro w v
  let f := fun x => ‖ω (w ++ plane.word x v) - ω w * ω v‖
  let g := fun x => links (doubled false w) (doubled true v) (twin ω x)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨C,_,hc⟩ := comparison (doubled false w) (doubled true v) (half_pos hε)
  have hu (x) : f x ≤ ε/2 + C*g x := by
    rw [show f x = _ from (split_distance h w v x).symm]
    exact hc _ (stable_words hs ht hk x) (fun _ => h.1.bound _)
  have hh := ((links_far h hp w v).const_mul C).const_add (ε/2)
  rw [mul_zero,add_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds (half_lt_self hε))] with x hx
  rw [dist_eq_norm]
  exact (hu x).trans_lt hx

end Iso

end XY.Square.Pulse
