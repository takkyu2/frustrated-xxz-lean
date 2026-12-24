module

public import XXZ.RotorPressure
public import XXZ.ClusterBound
public import XXZ.TorOrder

/-!
# Uniform order by the cluster upper bound and two rotated trials
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.RotorBox

open Momentum Instrument Pulse.Axis

variable {X : Type} [Fintype X] {L : ℕ} {t K x y z : ℝ} {ψ : Wave (Site L)} {ω : State}

theorem plane_edges (h : Selected t K ω) (ht : 0 < t) (hk : 0 ≤ K) (hu : 25*K ≤ 14*t) :
    0.12596 ≤ Cx ω ∧ Cz ω ≤ 0.10526 := by
  have he := plane t K (99/101) (20/101) (by norm_num) (by norm_num)
  rw [h.energy ht] at he
  have hu' := mul_le_mul_of_nonneg_left (Cluster.upper h ht) ht.le
  have hz : Cz ω ≤ 0.10526 := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*t-K by linarith)
    linarith only [hu',he,hu,ht]
  refine ⟨?_,hz⟩
  apply le_of_mul_le_mul_left _ ht
  linarith only [mul_le_mul_of_nonneg_left hz hk,he,hu,ht]

theorem axis_edges (h : Selected t K ω) (ht : 0 < t) (hk : 73*t ≤ 25*K) :
    Cx ω ≤ 0.11365 ∧ 0.1299 ≤ Cz ω := by
  have he := axis t K (99/101) (20/101) (by norm_num) (by norm_num)
  rw [h.energy ht] at he
  have hu := Cluster.upper h ht
  have hz : 0.1299 ≤ Cz ω := by
    apply le_of_mul_le_mul_left _ (show 0 < K-2*t by linarith)
    linarith only [mul_le_mul_of_nonneg_left hu ht.le,he,hk,ht]
  exact ⟨by linarith only [hz,hu],hz⟩

theorem plane_mass (h : Selected t K ω) (ht : 0 < t) (hk : 0 ≤ K) (hu : 25*K ≤ 14*t) :
    1/1000 < condensate ω := by
  obtain ⟨hx,hz⟩ := plane_edges h ht hk hu
  have ha : (2*t*Cx ω + K*Cz ω)/(2*t) ≤ Cx ω + 0.28*0.10526 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [hu,mul_le_mul_of_nonneg_left hz hk]
  have hb : (K*Cx ω + 2*t*Cz ω)/(2*t) ≤ 0.28*Cx ω + 0.10526 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ Cx ω by linarith),
      mul_le_mul_of_nonneg_left hz ht.le]
  have hh := h.plane_test ht hk (by norm_num : (0:ℝ) < 0.512) ha hb (by linarith) (by linarith)
  norm_num at hx hh
  linarith only [hx,hh]

theorem axis_mass (h : Selected t K ω) (ht : 0 < t) (hk : 73*t ≤ 25*K) :
    1/2000 < bz ω := by
  obtain ⟨hx,hz⟩ := axis_edges h ht hk
  have hp : 0 < K := by linarith
  have ha : 4*t*Cx ω/K ≤ 0.1557 := by
    rw [div_le_iff₀ hp]
    linarith only [hk,ht,mul_le_mul_of_nonneg_left hx ht.le]
  have hh := h.axis_test ht hp (by norm_num : (0:ℝ) < 0.524) ha (by norm_num)
  linarith only [hz,hh]

theorem large (ht : 0 < t) (hk : 73*t ≤ 25*K) (hw : Minimizes t K (2*K) ω) :
    1/2000 < bz ω := by
  obtain ⟨η,hη⟩ := select t K
  rw [Pulse.Axis.common ht (by linarith : 2*t < K) hw (hη.min ht)]
  exact axis_mass hη ht hk

theorem small (ht : 0 < t) (hk : 0 ≤ K) (hu : 25*K ≤ 14*t) :
    1/1000 < (M t K (2*K))^2/4 ∧
      (∀ ω, Minimizes t K (2*K) ω → 1/1000 < condensate ω) ∧
      ∀ a, Optical t K (2*K) a (drude t K (2*K) a) ∧ t/1000 < drude t K (2*K) a := by
  obtain ⟨η,hη⟩ := select t K
  have hp : K < 2*t := by linarith
  have ha := Pulse.center_agreement ht hk hp
  have hh := hη.min ht
  have hc := plane_mass hη ht hk hu
  rw [ha.M_sq hh] at hc
  refine ⟨hc,fun _ hw => by rwa [ha.M_sq hw],fun a => ?_⟩
  obtain ⟨D,hD,hb,_⟩ := center_weight ht hk hp hh
  rw [(hD a).drude_eq]
  exact ⟨hD a,by linarith only [hb,mul_lt_mul_of_pos_left hc ht]⟩

end XY.Square.RotorBox
