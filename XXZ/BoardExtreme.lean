module

public import XXZ.BoardAffine

/-!
# Extremal comparison for the Bragg weight without a purity assumption
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Axis

open Disk Neel Time CellOrder

variable {X : Type} [Fintype X] {L : ℕ} {U : Op (Site L)}
  {t K a b c s r ε δ : ℝ} {x y : Cell} {A B : Spot}
  {w : Observer} {ω η : State} {V : State → ℝ}


theorem above (ht : 0 < t) (hk : 0 < K) (h : PeriodicMin t K (2*K) 1 ω)
    (hm : ∀ ξ, PeriodicMin t K (2*K) 1 ξ → mag ξ ≤ a) :
    bz (cellMean 1 ω) ≤ a^2 := by
  have hv : Tendsto (fun L : ℕ => a^2 + 3*Real.sqrt (4*t/K) / (2*((L:ℝ)+3))) atTop (𝓝 (a^2)) :=
    by simpa using (Instrument.cost_tends (3*Real.sqrt (4*t/K))).const_add (a^2)
  apply ge_of_tendsto hv
  refine Eventually.of_forall fun L => ?_
  let W := fun η => checkerWindow (cellMean 1 η) (square L)
  have hc : Continuous W := by
    unfold W checkerWindow checkerCorr joint corr cellMean
    fun_prop
  obtain ⟨η,hη,he,hh⟩ := peak (compact_min t K (2*K) 1) h hc
    (fun _ _ _ hu => checker_mid _ (mean_mid 1 hu))
  have hp : Pure t K (2*K) 1 η := ⟨hη,hh⟩
  have hi := Instrument.checker_error ht.le hk hp.min.2 L
  have hj := bz_window h.2.1 (square L) univ_nonempty.map
  have hs : mag η ^ 2 ≤ a^2 := sq_le_sq.mpr ((max_bound hη hm).trans (le_abs_self _))
  rw [bragg ht hk hp] at hi
  unfold W at he
  linarith only [hi,hj,hs,he]

theorem below (ht : 0 < t) (hk : 0 < K) (h : PeriodicMin t K (2*K) 1 ω) :
    mag ω ^ 2 ≤ bz (cellMean 1 ω) := by
  apply ge_of_tendsto (bz_limit h.2.1)
  refine Eventually.of_forall fun L => ?_
  let W := fun η => 2*mag ω*mag η - checkerWindow (cellMean 1 η) (square L)
  have hc : Continuous W := by
    have hf : Continuous (fun η => checkerWindow (cellMean 1 η) (square L)) := by
      unfold checkerWindow checkerCorr joint corr cellMean
      fun_prop
    exact (continuous_const.mul mag_cont).sub hf
  obtain ⟨η,hη,he,hh⟩ := peak (compact_min t K (2*K) 1) h hc (by
    intro a b c hu
    unfold W
    rw [mag_mid hu,checker_mid _ (mean_mid 1 hu)]
    ring)
  have hp : Pure t K (2*K) 1 η := ⟨hη,hh⟩
  have hj := bz_window hp.min.2.1 (square L) univ_nonempty.map
  rw [bragg ht hk hp] at hj
  unfold W at he
  linarith only [hj,he,sq_nonneg (mag η - mag ω)]

end Axis

end XY.Square.Pulse
