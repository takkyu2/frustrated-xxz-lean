module

public import XXZ.CornerMoment

/-!
# The Néel sum rule on the entire face of minimizers
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Corner

open Finset CellOrder Pulse.Axis

variable {t K r s : ℝ} {ω η : State}

def probe (L : ℕ) (ω : State) :=
  window (cellMean 1 ω) (square L) + checkerWindow (cellMean 1 ω) (square L)

theorem probe_cont (L : ℕ) : Continuous (probe L) := by
  unfold probe window checkerWindow checkerCorr joint corr cellMean
  fun_prop

theorem probe_mid {ξ : State} (L : ℕ) (h : Mid ω η ξ) :
    probe L ω = (probe L η + probe L ξ)/2 := by
  rw [probe,window_mid _ (mean_mid 1 h),checker_mid _ (mean_mid 1 h)]
  unfold probe
  ring

theorem low (h : PeriodicMin t K (2*K) 1 ω) (L : ℕ) :
    condensate (cellMean 1 ω) + bz (cellMean 1 ω) ≤ probe L ω :=
  add_le_add (condensate_le h.2.1 (F := square L) univ_nonempty.map)
    (bz_window h.2.1 _ univ_nonempty.map)

theorem law (ht : 0 < t) (hw : Minimizes t (2*t) (2*(2*t)) ω) :
    condensate ω + bz ω = M t (2*t) (2*(2*t)) ^ 2 / 4 := by
  have hm := periodic_of_min hw 1
  have ha := compact_min t (2*t) (2*(2*t)) 1
  apply le_antisymm
  · let A := 3*Real.sqrt ((2*t+2*t)/t) + 3*Real.sqrt (4*t/(2*t))
    have hcost := (Instrument.cost_tends A).const_add (M t (2*t) (2*(2*t)) ^ 2 / 4)
    rw [add_zero] at hcost
    apply ge_of_tendsto hcost
    refine Eventually.of_forall fun L => ?_
    obtain ⟨η,hη,he,hx⟩ := peak ha hm (probe_cont L) (fun _ _ _ => probe_mid L)
    have hp : Pure t (2*t) (2*(2*t)) 1 η := ⟨hη,hx⟩
    have hl := low hm L
    have heq := pure_eq ht hp
    rw [mean_of_ti hw.1] at hl
    refine (hl.trans he).trans ?_
    unfold probe A
    rw [add_div]
    linarith only [heq,Instrument.pair_error ht (by positivity) hp.min.2 L,
      Instrument.checker_error ht.le (by positivity) hp.min.2 L]
  apply ge_of_tendsto ((condensate_limit hw.1).add (bz_limit hw.1))
  refine Eventually.of_forall fun L => ?_
  obtain ⟨η,hη,he,hx⟩ := peak ha hm (probe_cont L).neg (by
    intro x y z h
    change -(probe L z) = (-(probe L x) + -(probe L y))/2
    rw [probe_mid L h]
    ring)
  have hp : Pure t (2*t) (2*(2*t)) 1 η := ⟨hη,hx⟩
  have hh := (low hp.min L).trans (neg_le_neg_iff.mp he)
  rw [pure_eq ht hp,probe,mean_of_ti hw.1] at hh
  exact hh

end XY.Square.Corner
