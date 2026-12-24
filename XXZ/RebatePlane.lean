module

public import XXZ.RebateCriteria
public import XXZ.RotorOrder
public import XXZ.BathFormula

/-!
# Strengthened transverse order by a local second moment
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Momentum

open Finset Matrix Instrument Pulse.Axis

variable {L n j : ℕ} {t K r s a b A B C D J x y z : ℝ}
  {m : ℤ} {ψ : Wave (Site L)} {q : Bool} {p : Site L} {ω : State}

theorem gain_bound (ha : a ≤ A) (hb : B ≤ b) (ha' : 0 ≤ a) (hb' : 0 ≤ b)
    (C : ℝ) (hs : 0 ≤ s) :
    4*s*(a*0.245-b*0.1293)-s^2*C ≤ gain A B C s := by
  obtain ⟨h₁,h₂,h₃⟩ := coefficients
  unfold gain
  apply sub_le_sub _ le_rfl
  exact mul_le_mul_of_nonneg_left
    (sub_le_sub (mul_le_mul ha h₁ (by norm_num) (ha'.trans ha))
      (mul_le_mul hb h₃ h₂ hb')) (by positivity)

theorem Selected.plane_order (h : Selected t K ω) (ht : 0 < t) (hk : 0 ≤ K) (hu : 5*K ≤ 3*t) :
    1/1000 < condensate ω := by
  by_cases ho : 25*K ≤ 14*t
  · exact RotorBox.plane_mass h ht hk ho
  have he := Bath.plane ht.le hk (by norm_num : (0:ℝ) < 0.1034) (by norm_num)
  rw [h.energy ht,Bath.formula] at he
  norm_num at he
  have hz : Cz ω ≤ 0.10506 := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*t-K by linarith)
    linarith only [mul_le_mul_of_nonneg_left (Cluster.upper h ht) ht.le,he,hu,ht]
  have hx : 0.12606 ≤ Cx ω := by
    apply le_of_mul_le_mul_left _ ht
    linarith only [mul_le_mul_of_nonneg_left hz hk,he,hu,ht]
  have ha {y : ℝ} (hy : Cz ω ≤ y) (hn : 0 ≤ y) :
      (2*t*Cx ω + K*Cz ω)/(2*t) ≤ Cx ω + 0.30*y := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hu hn,mul_le_mul_of_nonneg_left hy hk]
  have hb {y : ℝ} (hy : Cz ω ≤ y) :
      (K*Cx ω + 2*t*Cz ω)/(2*t) ≤ 0.30*Cx ω + y := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hu (show 0 ≤ Cx ω by linarith),
      mul_le_mul_of_nonneg_left hy ht.le]
  by_cases hd : Cz ω ≤ 0.102
  · have hh := h.plane_test ht hk (by norm_num : (0:ℝ) < 0.516)
      (ha hd (by norm_num)) (hb hd) (by linarith) (by linarith)
    norm_num at hx hh
    linarith only [hx,hh]
  have hl : Cx ω + 0.28*0.102 ≤ (2*t*Cx ω + K*Cz ω)/(2*t) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [ho,mul_le_mul_of_nonneg_left (le_of_not_ge hd) hk]
  have hw : (2*t+K)^2 ≤ (2*t)^2*1.69 := by
    nlinarith only [pow_le_pow_left₀ (by positivity : 0 ≤ 2*t+K)
      (show 2*t+K ≤ 2*t*1.30 by linarith) 2]
  have hh := h.plane_gain ht hk (by norm_num : (0:ℝ) < 0.516)
    (ha hz (by norm_num)) (hb hz) (by linarith) (by linarith) 0.024 hw
  have hg := gain_bound hl (hb hz) (by linarith) (by linarith) 1.69
    (by norm_num : (0:ℝ) ≤ 0.024)
  norm_num at hx hh hg
  linarith only [hx,hh,hg]

end XY.Square.Momentum
