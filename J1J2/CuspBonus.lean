module

public import J1J2.CuspTransport
public import J1J2.RelativeGap

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix Finset

namespace CuspBound

open Cusp Time Expansion Selection Pulse.Iso Neel
open scoped ComplexOrder

variable {η : State} {i j k : Cell} {b d : Bool} {y z : ℝ}
variable {s : Series (1/2) 1 (2*1) η}

/-- The nearest-neighbor increment in any maximally ordered reference
state equals the thermodynamic jump, including its normalization. -/
theorem identifies (h : Top (1/2) η) (hr : 81/10000 ≤ radiusSq) :
    FrustratedXXZ.jump 0 = Cusp.bonus η := by
  have hp : 0 < radiusSq := by linarith
  have hb := (coarse 369).1.le.trans (coarse_bonus h hr)
  obtain ⟨u,v,hu,hv,hz,_,hx,hy,_⟩ := two_axes le_rfl (by norm_num : (0:ℝ) < 1/2)
  have ht := relative_rate h hb hu
  have hs := relative_rate h hb hv
  rw [hu.value,hz] at ht
  have he := isotropic_sum hv
  rw [hx,hy,zero_add,zero_add] at he
  rw [hv.value,he] at hs
  obtain ⟨D,hD⟩ := calibration hp
  have hl := hD.plane _ hu
  have hq := hD.axis _ hv
  rw [hz,mul_zero,add_zero] at hl
  rw [hx,hy,zero_add,mul_zero,sub_zero] at hq
  change leftRate 0 - rightRate 0 = _
  rw [← hl,← hq]
  apply mul_left_cancel₀ hp.ne'
  linarith only [ht,hs]

theorem uniform_of_bonus (hr : 81/10000 ≤ radiusSq)
    (hw : ∀ ξ, Top (1/2) ξ → y ≤ Cusp.bonus ξ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1/4 ∧ ∀ g, 0 ≤ g → g ≤ c →
      y / 2 ≤ FrustratedXXZ.jump g := by
  obtain ⟨ξ,hξ⟩ := top_exists (1/2)
  have ht := hw ξ hξ
  rw [← identifies hξ hr] at ht
  obtain ⟨_,c,hc,hu,hm⟩ := calibration_gap hr
  exact ⟨c,hc,hu,fun g hg he => (div_le_div_of_nonneg_right ht
    (by norm_num : (0:ℝ) ≤ 2)).trans (hm g hg he).1⟩

theorem positive (hr : 81/10000 ≤ radiusSq) :
    0 < iterateFloor 369 / 2 ∧ ∃ c : ℝ, 0 < c ∧ c ≤ 1/4 ∧ ∀ g, 0 ≤ g → g ≤ c →
      iterateFloor 369 / 2 ≤ FrustratedXXZ.jump g :=
  ⟨half_pos (coarse 369).1, uniform_of_bonus hr fun _ h => coarse_bonus h hr⟩


end CuspBound
end FrustratedXXZ
