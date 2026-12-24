module

public import XXZ.RemoveGrid
public import XXZ.ControlAgree

/-!
# Conditional variance estimate in the entire closed easy plane
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Selection

open Switch XY.Square.Dynamic Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

open Pulse Expansion Real
variable {t K μ : ℝ} {η : State} {A B : Spot} {q : Box t K μ}
variable {X : Type} [Fintype X] {κ : Type} [Fintype κ] {ε C z : ℝ}

variable {a : Series t K μ η} {F : ℕ → Spot}
variable {ι : Type} [Fintype ι] {u : κ → Waves a} {r : ℝ}

open Coins
variable {D : ℝ}
variable {s : Scale κ C}

variable {L : ℕ} {g : Site L → Waves a} {l : Scale (Site L) C}
variable {h E : ℝ} {x : Cell} {b : Bool}

theorem AlignedState.tile_bound (hw : AlignedState t K μ η) (ht : 0 < t)
    (hp : 0 < (amplitude η).re) (hf : Floor t K μ h E L) (hh : 0 < h)
    (hc : 2 * residue t K μ (Pulse.diff true x (x+step b)) η < C) (r : ℝ) :
    E + h*(volume L * transverse η) + h*((volume L-(L+3:ℝ))*
      (r * residue t K μ (Pulse.diff true x (x+step b)) η)) ≤
    volume L * (-pressure t K μ) + (8*|t|+4*|K|)*(L+3:ℝ) + 32*h*(volume L * (r^2*(8*C))) := by
  obtain ⟨a⟩ := hw.series
  have hv := diff_drive true x (x+step b)
  obtain ⟨F,hF⟩ := approach hw.minimum hv
  obtain ⟨a',u,hu⟩ := shadow_fit a hw.minimum hv.patch hF hc (basePt L x)
  have hn := (residue_bounds hw.minimum hv.patch).1
  obtain ⟨l⟩ := scale_exists (Site L) (show 0 < C by linarith only [hc,hn])
  have hs := (shadows hu).regular l ht hw.condensed rfl hp
  rw [← hw.minimum.pressure]
  exact (hf.limit hh hs r hu).trans (add_le_add (seam_total t K μ L hw.minimum.1) le_rfl)

theorem AlignedState.variance (hw : AlignedState t K μ η) (ht : 0 < t) (hk : |K| ≤ 2*t)
    (hp : 0 < (amplitude η).re)
    (hc : 2 * residue t K μ (Pulse.diff true x (x+step b)) η < C) (r : ℝ) :
    r * residue t K μ (Pulse.diff true x (x+step b)) η ≤
      M t K μ - transverse η + 256*r^2*C := by
  let d := residue t K μ (Pulse.diff true x (x+step b)) η
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨h,hh,hf⟩ := Profile.floor ht hk μ he
  let B := 8*|t|+4*|K|+h*r*d
  have hb : Tendsto (fun L : ℕ => B/(L+3:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 3 tendsto_natCast_atTop_atTop)
  have hx := ((box_pressure_limit t K μ).sub_const (pressure t K μ)).add hb
  rw [sub_self,add_zero] at hx
  have hz : h * (r*d - ((M t K μ - transverse η + 256*r^2*C)+ε)) ≤ 0 := by
    apply ge_of_tendsto hx
    filter_upwards [hf] with L hL
    have hv := hw.tile_bound ht hp
      (show Floor t K μ h ((-boxPressure t K μ L - h*(M t K μ+ε))*volume L) L from hL) hh hc r
    apply le_of_mul_le_mul_right _ (volume_pos L)
    have hm : B / (L+3:ℝ) * volume L = B*(L+3:ℝ) := by
      rw [volume_eq]
      have hs : 0 < (L+3:ℝ) := by positivity
      field_simp
    rw [add_mul,hm]
    unfold B d
    linarith only [hv]
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right hz hh)

theorem closed_control (ht : 0 < t) (hk : |K| ≤ 2*t) (μ : ℝ) :
    Pulse.Control t K μ 3072 := by
  intro η hw x b
  let d := residue t K μ (Pulse.diff true x (x+step b)) η
  have he : 0 ≤ M t K μ - transverse η := sub_nonneg.mpr hw.minimum.le_M
  by_cases hd : 0 < d
  · have hp : 0 < (amplitude η).re := by
      rcases hw.nonneg.eq_or_lt with hz|hp
      · obtain ⟨a⟩ := hw.series
        have hn := a.zero_exciter ht hw.minimum (by rw [hw.condensed,← hz]; simp)
        have ha := ((hn x true).sub (hn (x+step b) true)).residue_eq hw.minimum
          (diff_drive true x (x+step b))
        exact False.elim (hd.ne ha.symm)
      exact hp
    have hh := hw.variance (x := x) (b := b) ht hk hp
      (C := 3*d) (show 2*d < 3*d by linarith) (1/1536)
    change d ≤ _
    change 1/1536*d ≤ _ at hh
    linarith only [hh]
  exact (le_of_not_gt hd).trans (mul_nonneg (by norm_num) he)

theorem plane_agreement (ht : 0 < t) (hk : |K| < 2*t) (μ : ℝ) : Agree t K μ :=
  (closed_control ht hk.le μ).agree ht hk (by norm_num)


end XY.Square.Selection
