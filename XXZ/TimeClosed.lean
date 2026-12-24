module

public import XXZ.TimeUnique

/-!
# Passage to the infinite-volume equation by a uniform Taylor bound
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Time

open Expansion Finset Set Matrix
open scoped Matrix.Norms.L2Operator

variable {t K μ h E r s y z R D : ℝ} {ω η : State} {u v w : Word Cell}
  {c d : Weights} {F G : ℝ → State} {P Q : TableFlow}

theorem Solution.lip (hf : Solution c F) (hc : Within D c) (w : Word Cell)
    (hs : 0 ≤ s) (hy : 0 ≤ y) :
    ‖F y w - F s w‖ ≤ (w.length : ℝ)*(8*D)*‖y-s‖ := by
  refine (convex_Ici (0:ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (𝕜 := ℝ) (f' := fun x => -Expansion.layer c (F x) w)
    (f := fun x => F x w) (hf.deriv w) ?_ hs hy
  intro z hz
  rw [norm_neg]
  simpa only [mul_one] using hc.layer_bound zero_le_one w (f := F z) (fun v _ => hf.small v z hz)

def slope (D : ℝ) (w : Word Cell) := (w.length : ℝ)*(8*D)*((w.length+4:ℝ)*(8*D))

theorem Solution.taylor (hf : Solution c F) (hc : Within D c) (hd : 0 < D) (w : Word Cell)
    (hs : 0 ≤ s) (hy : 0 ≤ y) :
    ‖F y w - F s w - (y-s) • -Expansion.layer c (F s) w‖ ≤ slope D w * ‖y-s‖ * ‖y-s‖ := by
  let f := fun x : ℝ => F x w - x • -Expansion.layer c (F s) w
  let g := fun x : ℝ => -Expansion.layer c (F x) w - -Expansion.layer c (F s) w
  have hi : uIcc s y ⊆ Ici 0 := fun _ hz => (le_min hs hy).trans hz.1
  have he : F y w - F s w - (y-s) • -Expansion.layer c (F s) w = f y - f s := by
    unfold f
    rw [sub_smul]
    abel
  rw [he]
  refine (convex_uIcc s y).norm_image_sub_le_of_norm_hasDerivWithin_le (f' := g)
    ?_ ?_ left_mem_uIcc right_mem_uIcc
  · intro z hz
    have hd' := (hasDerivAt_id' z).smul_const (-Expansion.layer c (F s) w)
    rw [one_smul] at hd'
    exact ((hf.deriv w z (hi hz)).mono hi).sub hd'.hasDerivWithinAt
  · intro z hz
    have hl : ‖z-s‖ ≤ ‖y-s‖ := by
      rw [Real.norm_eq_abs,Real.norm_eq_abs]
      rcases mem_uIcc.mp hz with hz|hz
      · rw [abs_of_nonneg (sub_nonneg.mpr hz.1)]
        exact (sub_le_sub_right hz.2 _).trans (le_abs_self _)
      rw [abs_of_nonpos (sub_nonpos.mpr hz.2)]
      exact (neg_le_neg (sub_le_sub_right hz.1 _)).trans (neg_le_abs _)
    rw [show g z = -Expansion.layer c (F z - F s) w by unfold g; rw [layer_sub]; abel,norm_neg]
    unfold slope
    rw [mul_assoc _ ((w.length+4:ℝ)*(8*D))]
    refine hc.layer_bound (by positivity) _ ?_
    intro v hv
    have hh : (v.length:ℝ) ≤ w.length+4 := by exact_mod_cast hv
    exact (hf.lip hc v hs (hi hz)).trans (by gcongr)

variable {ι : Type} {l : Filter ι} {C : ι → Weights} {T : ι → ℝ → State}

theorem closed [l.NeBot] (ht : ∀ᶠ i in l, Solution (C i) (T i))
    (hc : ∀ᶠ i in l, Within D (C i)) (hd : 0 < D)
    (he : Tendsto C l (𝓝 c)) (hl : ∀ s, 0 ≤ s → Tendsto (fun i => T i s) l (𝓝 (F s))) :
    Solution c F where
  small w s hs := le_of_tendsto ((tendsto_pi_nhds.mp (hl s hs) w).norm)
    (ht.mono fun i hi => hi.small w s hs)
  deriv w s hs := by
    have hv : Tendsto (fun i => Expansion.layer (C i) (T i s) w) l
        (𝓝 (Expansion.layer c (F s) w)) :=
      tendsto_pi_nhds.mp (((continuous_layer (α := Weights × State) continuous_fst
        continuous_snd).tendsto _).comp (he.prodMk_nhds (hl s hs))) w
    refine hasDerivWithinAt_iff_isLittleO.mpr (Asymptotics.isLittleO_iff.mpr ?_)
    intro ε hε
    have hy : Tendsto (fun y => slope D w * ‖y-s‖) (𝓝[Ici 0] s) (𝓝 0) := by
      simpa only [sub_self,norm_zero,mul_zero] using
        (((show Tendsto (fun x => x) (𝓝[Ici 0] s) (𝓝 s) from nhdsWithin_le_nhds).sub_const s).norm.const_mul (slope D w))
    filter_upwards [hy.eventually (gt_mem_nhds hε),self_mem_nhdsWithin] with y h1 h2
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h1.le (norm_nonneg (y-s)))
    apply le_of_tendsto ((((tendsto_pi_nhds.mp (hl y h2) w).sub
      (tendsto_pi_nhds.mp (hl s hs) w)).sub (hv.neg.const_smul (y-s))).norm)
    filter_upwards [ht,hc] with i h i'
    exact h.taylor i' hd w hs h2

end Time

end XY.Square
