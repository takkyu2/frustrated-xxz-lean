module

public import XXZ.WeakPath

/-!
# A common condensate radius under vanishing stationary density gradients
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

theorem Good.square (h : Good t K μ ω) : condensate ω = (ordinate ω)^2/4 := by
  obtain ⟨η,ha,rfl⟩ := h.aligned
  rw [turn_ord ha.minimum,transverse_eq ha.minimum.1.1]
  have he : condensate (turnY η) = condensate η := by
    unfold condensate turnY
    simp only [window_rotate (show ‖-Complex.I‖ = 1 by simp)]
  rw [he,ha.condensed]
  ring

theorem Region.envelope (hr : Region t K μ) :
    ∃ g : ℝ → ℝ, Ray.Envelope g ∧
      (∀ x, 0 < x → g x ≤ Ray.penalized t K μ x) ∧
      ∀ ω, Good t K μ ω → ∀ x, x*ordinate ω - condensate ω ≤ g x := by
  choose U hU hup hlow using fun L => hr.windows (Ray.cut L)
  let f (L : ℕ) := score t K μ (U L)
  have hi (L : ℕ) (x : ℝ) : f L x ≤ |x| *2+0 := by
    refine ceiling fun ω hw => add_le_add (abs_le.mp (ord_mul hw _)).2 ?_
    exact (hup L _ hw).trans (neg_nonpos.mpr
      ((condensate_range hw.1).1.trans (condensate_le hw.1 (Ray.cut_nonempty L))))
  have hl (ω : State) (h : Good t K μ ω) (L : ℕ) (x : ℝ) :
      x*ordinate ω - window ω (Ray.cut L) ≤ f L x := by
    have hh := (hU L).bounded.test h.minimum x
    rwa [hlow L ω h] at hh
  let u := Ultrafilter.of (atTop (α := ℕ))
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hv (x : ℝ) : ∃ y, Tendsto (fun L => f L x) u (𝓝 y) := by
    obtain ⟨ω,hw⟩ := hr.reference
    have hh := (condensate_limit hw.minimum.1).eventually (gt_mem_nhds (lt_add_one _))
    have hc : ∀ᶠ L in (u : Filter ℕ), f L x ∈ Set.Icc
        (x*ordinate ω - (condensate ω + 1)) (|x| *2+0) := by
      filter_upwards [hh.filter_mono hu] with L hL
      exact ⟨(sub_le_sub_left (le_of_lt hL) _).trans (hl ω hw.toGood L x),hi L x⟩
    obtain ⟨y,_,hy⟩ := isCompact_Icc.ultrafilter_le_nhds' (u.map (fun L => f L x)) hc
    exact ⟨y,hy⟩
  choose g hg using hv
  refine ⟨g,envelope_below (l := (u : Filter ℕ)) (G := f)
    (fun L => (hU L).support hr.pos hr.upper hr.lower) (fun x _ => hg x) ⟨0,hi⟩,?_,?_⟩
  · intro x hx
    apply le_of_tendsto (hg x)
    refine Eventually.of_forall fun L => ceiling fun ω hw =>
      (add_le_add le_rfl (hup L ω hw)).trans ?_
    exact (window_ordinate hw (Ray.cut L) x).trans (Ray.ray_le t K μ L hx)
  intro ω h x
  exact le_of_tendsto_of_tendsto
    (((condensate_limit h.minimum.1).const_sub (x*ordinate ω)).mono_left hu) (hg x)
    (Eventually.of_forall fun L => hl ω h L x)

theorem Good.radius (h : Good t K μ ω) (hr : Region t K μ) :
    condensate ω = (M t K μ)^2/4 := by
  obtain ⟨g,hg,hu,hl⟩ := hr.envelope
  obtain ⟨η,hη⟩ := hr.reference
  have he : ∀ᶠ x in atTop, g x = x * M t K μ + -((M t K μ)^2/4) := by
    filter_upwards [Ray.large t K μ,eventually_gt_atTop (0:ℝ)] with x hx hx'
    have hh := hl _ hη.toGood x
    rw [hη.square,hη.max] at hh
    exact le_antisymm ((hu x hx').trans_eq hx) hh
  have hh : ∀ᶠ x in 𝓝[>] (0:ℝ), x*ordinate ω - condensate ω ≤
      x*M t K μ + -((M t K μ)^2/4) := by
    filter_upwards [self_mem_nhdsWithin] with x hx using (hl ω h x).trans_eq (hg.rigid he x hx)
  have ht : Tendsto (fun x => x) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hv := le_of_tendsto_of_tendsto
    ((ht.mul_const (ordinate ω)).sub_const (condensate ω))
    ((ht.mul_const (M t K μ)).add_const (-((M t K μ)^2/4))) hh
  exact le_antisymm h.minimum.condensate_le (by simpa using hv)

theorem Good.maximal (h : Good t K μ ω) (hr : Region t K μ) : ordinate ω = M t K μ := by
  have he := h.radius hr
  rw [h.square] at he
  have hn : 0 ≤ ordinate ω := by
    obtain ⟨η,ha,rfl⟩ := h.aligned
    rw [turn_ord ha.minimum,transverse_eq ha.minimum.1.1]
    exact mul_nonneg (by norm_num) ha.nonneg
  exact (sq_eq_sq₀ hn hr.ordered.le).mp (by linarith)


end Iso

end XY.Square.Pulse
