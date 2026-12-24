module

public import XXZ.RebatePlane

/-!
# Strengthened axial order with a tuned staggered trial
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Momentum

open Finset Matrix Instrument Pulse.Axis

variable {L n j : ℕ} {t K r s a b A B C D J x y z : ℝ}
  {m : ℤ} {ψ : Wave (Site L)} {q : Bool} {p : Site L} {ω : State}

theorem Selected.axis_order (h : Selected t K ω) (ht : 0 < t) (hk : 1431*t ≤ 500*K) :
    1/2000 < bz ω := by
  have he := Bath.axis ht.le (by linarith : 0 ≤ K) (by norm_num : (0:ℝ) < 0.11035) (by norm_num)
  rw [h.energy ht,Bath.formula] at he
  norm_num at he
  have hu := Cluster.upper h ht
  have hz : 0.12956 ≤ Cz ω := by
    apply le_of_mul_le_mul_left _ (show 0 < K-2*t by linarith)
    linarith only [mul_le_mul_of_nonneg_left hu ht.le,he,hk,ht]
  have hx : Cx ω ≤ 0.11382 := by linarith only [hz,hu]
  have hp : 0 < K := by linarith
  have ha : 4*t*Cx ω/K ≤ 0.15908 := by
    rw [div_le_iff₀ hp]
    linarith only [hk,ht,mul_le_mul_of_nonneg_left hx ht.le]
  by_cases hd : 4*t*Cx ω/K ≤ 0.156
  · have hh := h.axis_test ht hp (by norm_num : (0:ℝ) < 0.530) hd (by norm_num)
    norm_num at hz hh
    linarith only [hz,hh]
  have hw : (4*t)^2 ≤ K^2*1.954 := by
    nlinarith only [pow_le_pow_left₀ (by positivity : 0 ≤ 4*t)
      (show 4*t ≤ K*2000/1431 by linarith) 2,sq_nonneg K]
  have hh := h.axis_gain ht hp (by norm_num : (0:ℝ) < 0.530) ha (by norm_num) 0.019 hw
  have hg := gain_bound (le_of_not_ge hd) ha (by norm_num) (by norm_num) 1.954
    (by norm_num : (0:ℝ) ≤ 0.019)
  norm_num at hz hh hg
  linarith only [hz,hh,hg]

end XY.Square.Momentum
