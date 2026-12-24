module

public import XXZ.Doubling
public import XXZ.HalfCorr

/-!
# Uniform finite-size errors for each individual thermodynamic minimizer
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Instrument


variable {ω : State} {t K : ℝ}

theorem checker_bound_raw (ht : 0 ≤ t) (hk : 0 < K) (hm : Minimizes t K (2*K) ω) :
    Bound (checker ω) (4*t/K) := by
  have he : 4*t/K = strength true t K / (4*weight true t K) := by
    simp only [strength,weight,ite_true]
    ring
  rw [he]
  intro I O _ _ a i j u w
  exact bound true ht hk.le hm hk a i j u w

theorem checker_error (ht : 0 ≤ t) (hk : 0 < K) (hm : Minimizes t K (2*K) ω) (L : ℕ) :
    checkerWindow ω (square L) - bz ω ≤ 3*Real.sqrt (4*t/K) / (2*((L:ℝ)+3)) := by
  have he := Bound.square (checker_bound_raw ht hk hm) (checker_kernel hm.1)
    (by omega) (site_inside L) (site_card L)
  rw [square_checker hm.1,checker_weight hm.1,Nat.cast_add,Nat.cast_ofNat] at he
  exact he

theorem checker_lower (ht : 0 ≤ t) (hk : 0 < K) (hm : Minimizes t K (2*K) ω) :
    1/4 - 3 * Real.sqrt (4*t/K) / 2 ≤ bz ω := by
  have he := Bound.root (checker_bound_raw ht hk hm) (checker_kernel hm.1)
  rw [checker_weight hm.1,checker,checker_formula hm.1,joint_diag hm.1,stagger_zero] at he
  linarith

theorem checker_order (ht : 0 < t) (hk : 144*t < K) (hm : Minimizes t K (2*K) ω) :
    0 < bz ω := by
  have hp : 0 < K := by linarith
  apply lt_of_lt_of_le _ (checker_lower ht.le hp hm)
  have hh : Real.sqrt (4*t/K) < 1/6 :=
    (Real.sqrt_lt (by positivity) (by norm_num)).mpr ((div_lt_iff₀ hp).mpr (by linarith))
  linarith

theorem checker_uniform (ht : 0 < t) (hk : 256*t ≤ K) (hm : Minimizes t K (2*K) ω) :
    1/16 ≤ bz ω := by
  have hp : 0 < K := by linarith
  apply le_trans _ (checker_lower ht.le hp hm)
  have hh : Real.sqrt (4*t/K) ≤ 1/8 :=
    (Real.sqrt_le_iff.mpr ⟨by norm_num,(div_le_iff₀ hp).mpr (by linarith)⟩)
  linarith

theorem pair_error (ht : 0 < t) (hk : 0 ≤ K) (hm : Minimizes t K (2*K) ω) (L : ℕ) :
    window ω (square L) - condensate ω ≤ 3*Real.sqrt ((2*t+K)/t) / (2*((L:ℝ)+3)) := by
  have he := Bound.square (pair_bound ht hk hm) (oneBody_kernel hm.1)
    (by omega) (site_inside L) (site_card L)
  have hc : Gram.weight (oneBody ω) = condensate ω := by
    simp only [Gram.weight,condensate,square_window hm.1]
  rw [square_window hm.1,hc,Nat.cast_add,Nat.cast_ofNat] at he
  exact he

end XY.Square.Instrument
