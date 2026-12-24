module

public import J1J2.StripPrice

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Strip

variable {ω : State} {c d e f K g X Z t a : ℝ}

set_option maxHeartbeats 3000000 in
theorem Local.upper₁ (h : Local c d e f) : Check c d e f 0.373 0.373 0.14 := by
  unfold Check Controls a0 a1 a2 base r0 r1 r2
  rw [show initial 0.373 = 1.296 by norm_num [initial]]
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    linarith only [h.low,h.high,h.axial,h.axial',h.diag,h.diag',h.trans,h.vert,h.f_lower]

set_option maxHeartbeats 3000000 in
theorem Local.upper₂ (h : Local c d e f) : Check c d e f 0.373 0.257 0.14 := by
  unfold Check Controls a0 a1 a2 base r0 r1 r2
  rw [show initial 0.373 = 1.296 by norm_num [initial]]
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    linarith only [h.low,h.high,h.axial,h.axial',h.diag,h.diag',h.trans,h.vert,h.f_lower]

set_option maxHeartbeats 3000000 in
theorem Local.upper₃ (h : Local c d e f) : Check c d e f 0 0 0.14 := by
  unfold Check Controls a0 a1 a2 base r0 r1 r2
  rw [show initial 0 = 0.9 by norm_num [initial]]
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    linarith only [h.low,h.high,h.axial,h.axial',h.diag,h.diag',h.trans,h.vert,h.f_lower]

set_option maxHeartbeats 3000000 in
theorem Local.upper₄ (h : Local c d e f) : Check c d e f 0 (-0.489) 0.14 := by
  unfold Check Controls a0 a1 a2 base r0 r1 r2
  rw [show initial 0 = 0.9 by norm_num [initial]]
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    linarith only [h.low,h.high,h.axial,h.axial',h.diag,h.diag',h.trans,h.vert,h.f_lower]

set_option maxHeartbeats 3000000 in
theorem Local.lower₁ (h : Local c d e f) : Check c d e f 0.373 0 0 := by
  unfold Check Controls a0 a1 a2 base r0 r1 r2
  rw [show initial 0.373 = 1.296 by norm_num [initial]]
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    linarith only [h.low,h.high,h.axial,h.axial',h.diag,h.diag',h.trans,h.vert,h.f_lower]

set_option maxHeartbeats 3000000 in
theorem Local.lower₂ (h : Local c d e f) : Check c d e f 0 0 0 := by
  unfold Check Controls a0 a1 a2 base r0 r1 r2
  rw [show initial 0 = 0.9 by norm_num [initial]]
  refine ⟨?_,?_,?_,?_,?_⟩ <;>
    linarith only [h.low,h.high,h.axial,h.axial',h.diag,h.diag',h.trans,h.vert,h.f_lower]

theorem blend (hk : 0 ≤ K) (hg : 0 ≤ g) (hu : g ≤ threshold K)
    (h0 : Check c d e f Z 0 0) (h1 : Check c d e f Z t 0.14)
    (hT : 0 ≤ surplus K g c d e f) : 0 ≤ budget K g c d e f Z t := by
  have hk' : K ≤ 0.28 := by unfold threshold at hu; linarith
  have ha : 0 ≤ Pay K 0 c d e f Z t := by
    simpa only [Pay,budget,zero_mul,mul_zero] using h0.valid hk hk'
  have hb : 0 ≤ Pay K (threshold K) c d e f Z t := by
    rw [show threshold K = 0.14*(1-K/0.28) by unfold threshold; ring]
    exact h1.valid hk hk'
  have hp : 0 ≤ Pay K g c d e f Z t := by
    rcases hg.eq_or_lt with h|h
    · rwa [← h]
    apply nonneg_of_mul_nonneg_right _ (h.trans_le hu)
    have hm : 0 ≤ (threshold K-g)*Pay K 0 c d e f Z t +
        g*Pay K (threshold K) c d e f Z t :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr hu) ha) (mul_nonneg hg hb)
    apply hm.trans_eq
    unfold Pay surplus trial budget
    ring
  have hm := mul_nonneg (show 0 ≤ mult Z (K/0.28) by unfold mult initial; split <;> positivity) hT
  exact hm.trans (sub_nonneg.mp hp)

theorem Local.pay (h : Local c d e f) (hk : 0 ≤ K) (hg : 0 ≤ g) (hu : g ≤ threshold K)
    (hT : 0 ≤ surplus K g c d e f) :
    0.489*Band.lo K g c d e f + 0.373*max (Band.hi K g c d e f) 0 ≤
      (1-2*g)*(4*0.51*(c-1/5000)-0.489*0.51^2) := by
  have h1 := blend hk hg hu h.lower₁ h.upper₁ hT
  have h2 := blend hk hg hu h.lower₁ h.upper₂ hT
  have h3 := blend hk hg hu h.lower₂ h.upper₃ hT
  have h4 := blend hk hg hu h.lower₂ h.upper₄ hT
  unfold budget at h1 h2 h3 h4
  rcases le_total 0 (Band.hi K g c d e f) with hh|hh
  · rw [max_eq_left hh,Band.hi,Band.lo]
    rcases le_total 0 (g*(f+K*e)) with hv|hv
    · rw [min_eq_left hv]
      linarith only [h1]
    rw [min_eq_right hv]
    linarith only [h2]
  rw [max_eq_right hh,Band.lo]
  rcases le_total 0 (g*(f+K*e)) with hv|hv
  · rw [min_eq_left hv]
    linarith only [h3]
  rw [min_eq_right hv]
  linarith only [h4]

end Strip
end FrustratedXXZ
