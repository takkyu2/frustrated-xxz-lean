module

public import XXZ.TorWeight
public import XXZ.BoardRigid
public import XXZ.CenterCircle

/-!
# Explicit simultaneous criteria at reciprocal spin anisotropies
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Momentum

open Finset Instrument Pulse.Axis

variable {L : ℕ} {t K r x z d : ℝ} {ω : State} {ψ : Wave (Site L)} {m : ℤ}

theorem certified (hx : 9/76 ≤ x) :
    1/2000 < x - ((0.48^2+10/9*x)*0.489+(10/9*x)*0.373)/(4*0.48) := by
  norm_num
  linarith

theorem Selected.large (h : Selected t K ω) (ht : 0 < t) (hk : 18*t ≤ 5*K) :
    1/2000 < bz ω := by
  have hp : 0 < K := by linarith
  have hc : Cx ω ≤ Cz ω := by
    apply le_of_mul_le_mul_left _ (show 0 < K-2*t by linarith)
    linarith only [h.compare ht]
  have he : K/2 ≤ (8*t+2*K)*Cz ω := by
    linarith only [(h.trials ht).2,mul_le_mul_of_nonneg_left hc ht.le]
  have hz : 9/76 ≤ Cz ω := by
    apply le_of_mul_le_mul_left _ (show 0 < 8*t+2*K by positivity)
    linarith only [hk,he]
  have hu : 4*t*Cx ω/K ≤ 10/9*Cz ω := by
    rw [div_le_iff₀ hp]
    linarith only [mul_le_mul_of_nonneg_left hc ht.le,
      mul_le_mul_of_nonneg_right hk (show 0 ≤ Cz ω by linarith)]
  exact (certified hz).trans_le (h.axis_test ht hp (by norm_num : (0:ℝ) < 0.48) hu (by linarith))

theorem Selected.small (h : Selected t K ω) (ht : 0 < t) (hk : 0 ≤ K) (hu : 9*K ≤ 2*t) :
    1/1000 < condensate ω := by
  have hc : Cz ω ≤ Cx ω :=
    sub_nonneg.mp (nonneg_of_mul_nonneg_right (h.compare ht) (by linarith))
  have he : t ≤ (8*t+2*K)*Cx ω := by
    linarith only [(h.trials ht).1,mul_le_mul_of_nonneg_left hc hk]
  have hx : 9/76 ≤ Cx ω := by
    apply le_of_mul_le_mul_left _ (show 0 < 8*t+2*K by positivity)
    linarith only [hu,he]
  have hl := mul_le_mul_of_nonneg_right hu (show 0 ≤ Cx ω by linarith)
  have ha : (2*t*Cx ω + K*Cz ω)/(2*t) ≤ 10/9*Cx ω := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hl,mul_le_mul_of_nonneg_left hc hk]
  have hb : (K*Cx ω + 2*t*Cz ω)/(2*t) ≤ 10/9*Cx ω := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hl,mul_le_mul_of_nonneg_left hc ht.le]
  have hn : 0 ≤ 10/9*Cx ω := by linarith
  linarith only [(certified hx).trans_le (h.plane_test ht hk (by norm_num : (0:ℝ) < 0.48)
    ha hb hn hn)]

theorem large (ht : 0 < t) (hk : 18*t ≤ 5*K) (hw : Minimizes t K (2*K) ω) :
    1/2000 < bz ω := by
  obtain ⟨η,hη⟩ := select t K
  rw [Pulse.Axis.common ht (by linarith : 2*t < K) hw (hη.min ht)]
  exact hη.large ht hk

theorem small (ht : 0 < t) (hk : 0 ≤ K) (hu : 9*K ≤ 2*t) :
    1/1000 < (M t K (2*K))^2/4 ∧
      (∀ ω, Minimizes t K (2*K) ω → 1/1000 < condensate ω) ∧
      ∀ a, Optical t K (2*K) a (drude t K (2*K) a) ∧ t/1000 < drude t K (2*K) a := by
  obtain ⟨η,hη⟩ := select t K
  have hp : K < 2*t := by linarith
  have ha := Pulse.center_agreement ht hk hp
  have hh := hη.min ht
  have hc := hη.small ht hk hu
  rw [ha.M_sq hh] at hc
  refine ⟨hc,fun _ hw => by rwa [ha.M_sq hw],fun a => ?_⟩
  obtain ⟨D,hD,hb,_⟩ := center_weight ht hk hp hh
  rw [(hD a).drude_eq]
  exact ⟨hD a,by linarith only [hb,mul_lt_mul_of_pos_left hc ht]⟩

end XY.Square.Momentum
