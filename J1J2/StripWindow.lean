module

public import J1J2.StripPass

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Strip

variable {ω : State} {c d e f K g X Z t a : ℝ}

theorem window_pos (hk : 0 ≤ K) (hg : 0 ≤ g)
    (hu : g ≤ threshold K) (hT : 0 ≤ surplus K g c d e f)
    (hd : -1/4 ≤ d) (hf : f ≤ 1/4) :
    0 ≤ Band.lo K g c d e f := by
  unfold Band.lo
  apply sub_nonneg.mpr
  apply (min_le_left _ _).trans
  unfold threshold at hu
  unfold surplus trial at hT
  have hk' : K ≤ 0.28 := by linarith
  have hg' : g ≤ 0.14 := by linarith
  linarith only [hT,hk,hg',hk',mul_le_mul_of_nonneg_left hd hk,
    mul_le_mul_of_nonneg_left hf (mul_nonneg hg hk),
    mul_le_mul hg' hk' hk (by norm_num),mul_nonneg hg hk]

theorem order_of_local (hk : 0 ≤ K) (hg : 0 ≤ g) (hu : g ≤ threshold K)
    (hw : Minimizer (1/2) K g ω) (hb : Balanced ω)
    (h : Local (cNN ω) (dNN ω) (cDiag ω) (dDiag ω)) : 1/5000 ≤ bx ω := by
  have ht := trial_pos hk hg hw
  have hz := h.pay hk hg hu ht
  have hh := window_pos hk hg hu ht (by
    unfold dNN axialMean
    linarith only [(abs_le.mp (z_cap hw.1 (step false))).2,
      (abs_le.mp (z_cap hw.1 (step true))).2]) (abs_le.mp (z_diag_cap hw.1)).2
  unfold threshold at hu
  have h1 : 0 < 1-2*g := by linarith
  have h2 : g < 1/2 := by linarith
  let L := Band.lo K g (cNN ω) (dNN ω) (cDiag ω) (dDiag ω)
  let H := Band.hi K g (cNN ω) (dNN ω) (cDiag ω) (dDiag ω)
  have hm : Majorant ω K g (L/(1-2*g)) (max H 0/(1-2*g)) := by
    intro x y hx hx' hy hy'
    apply (Band.affine hk (by linarith) hg h2 hb le_rfl le_rfl x y hx hx' hy hy').trans
    exact mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (le_max_left H 0) h1.le) hx)) h1.le
  have he := hm.atom hk hg h2 hw (by norm_num : (0:ℝ) < 0.51)
    (div_nonneg hh h1.le) (div_nonneg (le_max_right _ _) h1.le)
  rw [hb.near_eq] at he
  apply le_trans _ he
  rw [le_sub_comm,div_le_iff₀ (by norm_num)]
  apply le_of_mul_le_mul_right _ h1
  rw [add_mul,mul_right_comm _ (0.373:ℝ),div_mul_cancel₀ _ h1.ne',
    mul_right_comm _ (0.489:ℝ),add_mul,div_mul_cancel₀ _ h1.ne']
  unfold L H
  linarith only [hz]

end Strip
end FrustratedXXZ
