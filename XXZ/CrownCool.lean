module

public import XXZ.HeatTangent
public import XXZ.Plateau

/-!
# Fixed-side cooling and the full-sequence limit of centered pressures
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Crown

open Finset

variable {t K h β a c C ρ : ℝ} {L R : ℕ}

def excess (t K h β : ℝ) (L : ℕ) :=
  thermalPressure t K (2*K+h) β L - thermalPressure t K (2*K) β L - h/2

def deviation (t K h β : ℝ) :=
  heatPressure t K (2*K+h) β - heatPressure t K (2*K) β - h/2

theorem centered (t K h : ℝ) (hb : 0 < β) (L : ℕ) :
    0 ≤ excess t K h β L := by
  have ht := Heat.finite_support t K (2*K) (2*K+h) hb L
  rw [gibbs_half] at ht
  unfold excess; linarith

theorem fixed_side (t K μ : ℝ) (L : ℕ) :
    Tendsto (fun β => thermalPressure t K μ β L) atTop (𝓝 (boxPressure t K μ L)) := by
  have h := (eventually_gt_atTop (0:ℝ)).mono fun β hβ => Heat.cold t K μ L hβ
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa only [add_zero,id_eq] using
      (tendsto_const_nhds.div_atTop (a:=(1:ℝ)) (tendsto_id (α:=ℝ))).const_add (boxPressure t K μ L))
    (h.mono fun _ h => h.1) (h.mono fun _ h => h.2)

theorem bulk (t K h : ℝ) (hb : 0 < β) :
    Tendsto (excess t K h β) atTop (𝓝 (deviation t K h β)) :=
  ((Heat.heat_limit t K (2*K+h) hb).sub (Heat.heat_limit t K (2*K) hb)).sub_const _

theorem sample (N R : ℕ) (hr : 0 < R) :
    ∃ᶠ L : ℕ in atTop, N ≤ L ∧ 2*R ∣ L+3 := by
  refine frequently_atTop.mpr fun n => ?_
  have hx : 1 ≤ 2*R := by omega
  have hh := Nat.mul_le_mul_right (N+n+3) hx
  rw [one_mul] at hh
  refine ⟨2*R*(N+n+3)-3,by omega,by omega,⟨N+n+3,?_⟩⟩
  omega

structure Estimate (t K a c C : ℝ) (R N : ℕ) (b : ℝ) : Prop where
  stride : 0 < R
  radius : 0 < a
  decay : 0 < c
  scale : 0 < C
  bound : ∀ L, N ≤ L → 2*R ∣ L+3 → ∀ β : ℝ, b ≤ β → 0 < β →
    ∀ h : ℝ, |h| ≤ a → excess t K h β L ≤ C * Real.exp (-(β*c))

variable {N : ℕ} {b : ℝ} (e : Estimate t K a c C R N b)
include e

theorem Estimate.gap (hl : N ≤ L) (hr : 2*R ∣ L+3) : ChargeGap t K L a := by
  apply (gap_iff t K L e.radius.le).mpr
  intro h hh
  refine le_antisymm ?_ (box_center_lower ..)
  have hp := ((fixed_side t K (2*K+h) L).sub (fixed_side t K (2*K) L)).sub_const (h/2)
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_id (α:=ℝ)).atTop_mul_const e.decay)
  have hq := le_of_tendsto_of_tendsto hp (he.const_mul C) <| by
    filter_upwards [eventually_ge_atTop b,eventually_gt_atTop (0:ℝ)] with β hβ hpos
    exact e.bound L hl hr β hβ hpos h hh
  linarith

theorem Estimate.radius_le_width : a ≤ width t K :=
  width_of_gaps e.radius.le ((sample N R e.stride).mono fun _ h => e.gap h.1 h.2)

theorem Estimate.hot (hb : b ≤ β) (hp : 0 < β) (hh : |h| ≤ a) :
    deviation t K h β ≤ C * Real.exp (-(β*c)) :=
  le_of_tendsto_of_tendsto_of_frequently (bulk t K h hp) tendsto_const_nhds
    ((sample N R e.stride).mono fun L u => e.bound L u.1 u.2 β hb hp h hh)

end XY.Square.Crown
