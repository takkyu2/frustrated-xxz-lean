module

public import J1J2.TorusMagnet

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix

namespace TorusWindow

variable {N : ℕ → ℕ} {φ : ∀ n, Wave (Site (N n))} {q : Bool} {ω : State}
  {t K g : ℝ} {u v w : ℕ → ℝ}

/-- Sequence of even tori with varying nonnegative couplings below the reflection-positivity threshold,
without performing translation averaging of the chosen ground vectors. -/
structure Boxes (N : ℕ → ℕ) (φ : ∀ n, Wave (Site (N n))) (u v w : ℕ → ℝ) : Prop where
  grows : Tendsto N atTop atTop
  even : ∀ n, Even (N n + 3)
  pos : ∀ n, 0 < u n
  vertical : ∀ n, 0 ≤ v n
  diag : ∀ n, 0 ≤ w n
  upper : ∀ n, w n < 1/2
  ground : ∀ n, TorusGround (u n) (v n) (w n) (φ n)

def converges (φ : ∀ n, Wave (Site (N n))) (ω : State) :=
  Tendsto (fun n => inBox (N n) (φ n)) atTop (𝓝 ω)

theorem Boxes.minimum (b : Boxes N φ u v w) (hs : converges φ ω)
    (ht : Tendsto u atTop (𝓝 t)) (hk : Tendsto v atTop (𝓝 K)) (hg : Tendsto w atTop (𝓝 g)) :
    Ground t K g ω := by
  have ha : Tendsto (fun n => averaged (N n) (φ n)) atTop (𝓝 ω) :=
    Tendsto.congr (f₁ := fun n => inBox (N n) (φ n))
      (fun n => ((b.ground n).average_eq (b.even n) (b.pos n) (b.vertical n) (b.diag n)
        (b.upper n)).symm) hs
  refine ⟨averaged_limit b.grows (fun n => (b.ground n).1) ha,fun ξ hξ => ?_⟩
  have hc : Continuous (fun p : ℝ × ℝ × ℝ × State => density p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    unfold density bondMean pair joint
    fun_prop
  have hx := (approx_limit (twist_ti hξ)).comp b.grows
  have he := hc.continuousAt.tendsto.comp (ht.prodMk_nhds (hk.prodMk_nhds (hg.prodMk_nhds hx)))
  change Tendsto (fun n => density (u n) (v n) (w n) (approx (twist ξ) (N n))) atTop
    (𝓝 (density t K g (twist ξ))) at he
  rw [density_twist] at he
  apply le_of_tendsto_of_tendsto (physical_limit ht hk hg ha) he
  exact Eventually.of_forall fun n => ((b.ground n).average (b.even n)).le.trans
    (box_comparison (twist_ti hξ).1 _ _ _ _)

theorem Boxes.rotation (b : Boxes N φ u v w) (hs : converges φ ω) :
    XY.phase Complex.I ω = ω := by
  have hc : Continuous (XY.phase Complex.I) := by
    apply continuous_pi
    intro word
    exact continuous_const.mul (continuous_apply word)
  apply tendsto_nhds_unique (hc.continuousAt.tendsto.comp hs)
  unfold converges at hs
  exact hs.congr fun n => ((b.ground n).phase (b.even n) (b.pos n) (b.vertical n)
    (b.diag n) (b.upper n) Complex.norm_I).symm

theorem Boxes.full_limit (b : Boxes N φ u v w) (hs : converges φ ω)
    (ht : Tendsto u atTop (𝓝 t)) (hk : Tendsto v atTop (𝓝 K)) (hg : Tendsto w atTop (𝓝 g))
    (hu : g < 1/2) (hp : 0 < Instrument.weight q t K) :
    Tendsto (fun n => magnet q (φ n)) atTop (𝓝 (atom q (twist ω))) := by
  have hw : Tendsto (fun i => Instrument.weight q (u i) (v i)) atTop (𝓝 (Instrument.weight q t K)) := by
    cases q
    · exact ht.const_mul 2
    · exact hk
  have hc : Tendsto (fun i => irFactor q (u i) (v i) (w i)) atTop (𝓝 (irFactor q t K g)) := by
    have hn := (mul_pos (by norm_num : (0:ℝ)<4) (weighted_pos hu hp)).ne'
    unfold irFactor
    apply Tendsto.div _ _ hn
    · apply (hg.const_add 1).mul
      cases q
      · exact ((ht.const_mul 2).add hk).const_mul 2
      · exact ht.const_mul 16
    · have hl := (hg.const_mul 2).const_sub 1
      apply Tendsto.const_mul
      cases q
      · exact (hl.mul ht).const_mul 2
      · exact hl.mul hk
  have he (r : ℕ) := (boxMoment_cont q r).continuousAt.tendsto.comp
    (twist_continuous.continuousAt.tendsto.comp hs)
  have hf (r : ℕ) : ∀ᶠ n in atTop,
      magnet q (φ n) ≤ boxMoment q r (twist (inBox (N n) (φ n))) ∧
      boxMoment q r (twist (inBox (N n) (φ n))) - magnet q (φ n) ≤
        4*charge q (u n) (v n) (w n)/((r:ℝ)+3) := by
    filter_upwards [b.grows.eventually (eventually_ge_atTop r),hw.eventually (lt_mem_nhds hp)]
      with n hn hp'
    exact window_bounds (b.even n) (b.pos n) (b.vertical n) (b.diag n) (b.upper n) hp'
      (b.ground n) hn
  have hl := moment_limit q (twist_ti (b.minimum hs ht hk hg).1)
  have hr : Tendsto (fun r : ℕ => 4*charge q t K g/((r:ℝ)+3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun r => by linarith)
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun a ha => ?_⟩
  · obtain ⟨r,hr'⟩ := ((hl.sub hr).eventually (lt_mem_nhds
      (show a < atom q (twist ω) - 0 by simpa using ha))).exists
    have hlim := (he r).sub (((hc.const_add (1/4)).const_mul 4).div_const ((r:ℝ)+3))
    filter_upwards [hlim.eventually (lt_mem_nhds hr'),hf r] with n hn hn'
    exact hn.trans_le (sub_le_comm.mp hn'.2)
  obtain ⟨r,hr'⟩ := (hl.eventually (gt_mem_nhds ha)).exists
  filter_upwards [(he r).eventually (gt_mem_nhds hr'),hf r] with n hn hn'
  exact hn'.1.trans_lt hn

end TorusWindow
end FrustratedXXZ
