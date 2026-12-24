module

public import XXZ.WeakLimit

/-!
# Linear maximization with a rigid orbit of exposed states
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

theorem top_aligned (hr : Region t K μ) (hw : Minimizes t K μ ω)
    (he : transverse ω = M t K μ) : AlignedState t K μ ω := by
  obtain ⟨η,hη,hv⟩ := aligned_max hr.pos K μ
  rwa [show ω = η from Upper.maximizer_unique hr.pos hr.bound ⟨hw,he⟩ ⟨hη.minimum,hv⟩]

theorem flat_orbit (hr : Region t K μ) (hw : Extremal t K μ ω) (hf : Zflat t K μ ω)
    (hη : Minimizes t K μ η) (hm : transverse η = M t K μ) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ ω = phase z η := by
  obtain ⟨ξ,hξ,ha,he⟩ := aligned_choice hr.pos hw
  have hh : Good t K μ (turnY ξ) :=
    ⟨⟨ξ,hξ,rfl⟩,Zflat.transfer hw.1 (turn_min hξ.minimum)
      (fun u h => (ha u h).trans (phase_neutral (by simp : ‖-Complex.I‖ = 1) ξ u h).symm) hf⟩
  have hv := hh.maximal hr
  rw [turn_ord hξ.minimum,transverse_eq hξ.minimum.1.1,he] at hv
  have hn : amplitude ω ≠ 0 := by
    intro hz
    rw [hz,norm_zero,mul_zero] at hv
    exact hr.ordered.ne hv
  obtain ⟨u,z,hz,hω,hu,_⟩ := rotate_extreme hr.pos hw hn
  have ht : transverse u = M t K μ := by
    rw [hω,phase_amplitude,norm_mul,hz,one_mul] at hv
    have hh : (amplitude u).re = ‖amplitude u‖ := by
      have hl := amplitude_le hu.minimum.1
      rw [hu.condensed] at hl
      exact le_antisymm (Complex.re_le_norm _) (le_of_sq_le_sq hl hu.nonneg)
    rw [transverse_eq hu.minimum.1.1,hh,hv]
  exact ⟨z,hz,hω.trans (congrArg (phase z)
    (Upper.maximizer_unique hr.pos hr.bound ⟨hu.minimum,ht⟩ ⟨hη,hm⟩))⟩

def Midpoint (t K μ : ℝ) (V : State → ℝ) :=
  ∀ ⦃ω η ξ⦄, Minimizes t K μ ω → Minimizes t K μ η → Minimizes t K μ ξ →
    Mid ω η ξ → V ω = (V η + V ξ)/2

structure Rule (t K μ : ℝ) (V : State → ℝ) : Prop where
  cont : ContinuousOn V {ω | Minimizes t K μ ω}
  mid : Midpoint t K μ V
  support : Ray.Envelope (score t K μ V)
  flat : ∀ v, 0 < v → ∀ ω, Extremal t K μ ω → amplitude ω ≠ 0 →
    score t K μ V v = v*ordinate ω + V ω → Zflat t K μ ω

theorem Rule.extreme (h : Rule t K μ V) (v : ℝ) :
    ∃ ω, Extremal t K μ ω ∧ score t K μ V v = v*ordinate ω + V ω := by
  let f (ω) := v*ordinate ω + V ω
  let S := {ω | Minimizes t K μ ω}
  let T := {ω | Minimizes t K μ ω ∧ score t K μ V v ≤ f ω}
  have hc := min_compact t K μ
  have hf : ContinuousOn f S := (continuous_const.mul ordinate_cont).continuousOn.add h.cont
  have ht : IsCompact T :=
    hc.of_isClosed_subset (hc.isClosed.isClosed_le continuousOn_const hf)
      (show T ⊆ S from fun _ hw => hw.1)
  obtain ⟨u,hu,he,hh⟩ := score_max h.cont v
  obtain ⟨ω,⟨hw,hv⟩,_,hx⟩ := peak ht (show u ∈ T from ⟨hu,he.le⟩)
    (f := fun _ => 0) continuous_const (fun _ _ _ _ => by norm_num)
  refine ⟨ω,⟨hw,?_⟩,le_antisymm hv (hh ω hw)⟩
  intro η ξ hη hξ hm
  have he' : f ω = (f η + f ξ)/2 := by
    unfold f
    rw [ordinate_mid hm,h.mid hw hη hξ hm]
    ring
  have hb (θ) (hθ : Minimizes t K μ θ) : f θ ≤ score t K μ V v := hh _ hθ
  exact hx η ⟨hη,by linarith only [he',hv,hb ξ hξ]⟩ ξ
    ⟨hξ,by linarith only [he',hv,hb η hη]⟩ hm

def Controlled (η : State) (V : State → ℝ) :=
  ∃ C : ℝ, ∀ z : ℂ, ‖z‖ = 1 →
    V (phase z η) ≤ V (turnY η) + C*(ordinate (turnY η) - ordinate (phase z η))

theorem Rule.compare (h : Rule t K μ V) (hr : Region t K μ) (hη : Minimizes t K μ η)
    (hm : transverse η = M t K μ) (hc : Controlled η V) (hw : Minimizes t K μ ω) :
    V ω ≤ V (turnY η) := by
  have hy := turn_min hη
  have hx := (turn_ord hη).trans hm
  obtain ⟨C,hC⟩ := hc
  obtain ⟨B,hB⟩ := Bounded.cont h.cont
  have he : ∀ᶠ v in atTop, score t K μ V v = v * M t K μ + V (turnY η) := by
    filter_upwards [eventually_ge_atTop C,eventually_gt_atTop (0:ℝ),
      eventually_gt_atTop ((B-V (turnY η))/M t K μ)] with v hv hp hb
    have hl := score_le h.cont hy v
    rw [hx] at hl
    refine le_antisymm ?_ hl
    obtain ⟨ξ,hξ,hf⟩ := h.extreme v
    have hn : amplitude ξ ≠ 0 := by
      intro hz
      rw [ordinate_eq hξ.1.1.1,hz,Complex.zero_im,mul_zero,mul_zero,zero_add] at hf
      linarith only [hf,hl,(abs_le.mp (hB ξ hξ.1)).2,(div_lt_iff₀ hr.ordered).mp hb]
    obtain ⟨z,hz,rfl⟩ := flat_orbit hr hξ (h.flat v hp ξ hξ hn hf) hη hm
    have hg := hC z hz
    rw [hx] at hg
    linarith only [hf,hg,mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr (ordinate_le hξ.1))]
  have ht : Tendsto (fun x => x) (𝓝[>] (0:ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  have hl : ∀ᶠ x in 𝓝[>] (0:ℝ), x*ordinate ω + V ω ≤ x*M t K μ + V (turnY η) := by
    filter_upwards [self_mem_nhdsWithin] with x hv using
      (score_le h.cont hw x).trans_eq (h.support.rigid he x hv)
  simpa using le_of_tendsto_of_tendsto ((ht.mul_const _).add_const _) ((ht.mul_const _).add_const _) hl


end Iso

end XY.Square.Pulse
