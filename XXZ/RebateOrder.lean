module

public import XXZ.SpectrumAxis

/-!
# Transferring both bounds to the full set of minimizers
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Rebate

open Finset Matrix Instrument Pulse.Axis Momentum

variable {L n j : ℕ} {t K r s a b A B C D J x y z : ℝ}
  {m : ℤ} {ψ : Wave (Site L)} {q : Bool} {p : Site L} {ω : State}

theorem large (ht : 0 < t) (hk : 133*t ≤ 50*K) (hw : Minimizes t K (2*K) ω) :
    1/2000 < bz ω := by
  obtain ⟨η,hη⟩ := select t K
  rw [Pulse.Axis.common ht (by linarith : 2*t < K) hw (hη.min ht)]
  exact Spectrum.axis_order hη ht hk

theorem small (ht : 0 < t) (hk : 0 ≤ K) (hu : 100*K ≤ 89*t) :
    1/1000 < (M t K (2*K))^2/4 ∧
      (∀ ω, Minimizes t K (2*K) ω → 1/1000 < condensate ω) ∧
      ∀ a, Optical t K (2*K) a (drude t K (2*K) a) ∧ t/1000 < drude t K (2*K) a := by
  obtain ⟨η,hη⟩ := select t K
  have hp : K < 2*t := by linarith
  have ha := Pulse.center_agreement ht hk hp
  have hh := hη.min ht
  have hc := Spectrum.plane_order hη ht hk hu
  rw [ha.M_sq hh] at hc
  refine ⟨hc,fun _ hw => by rwa [ha.M_sq hw],fun a => ?_⟩
  obtain ⟨D,hD,hb,_⟩ := center_weight ht hk hp hh
  rw [(hD a).drude_eq]
  exact ⟨hD a,by linarith only [hb,mul_lt_mul_of_pos_left hc ht]⟩

end XY.Square.Rebate
