module

public import XXZ.TimeBox

/-!
# The positive-time thermodynamic limit at fixed local words
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Time

open Expansion Finset Set Matrix
open scoped Matrix.Norms.L2Operator

variable {t K μ h E r s y z R D : ℝ} {ω η : State} {u v w : Word Cell}
  {c d : Weights} {F G : ℝ → State} {P Q : TableFlow}

open Upper.Generating Selection Pulse.Iso
variable {q : Box t K μ} {a : Series t K μ η} {L : ℕ}

def Approximates (a : Series t K μ η) (P : TableFlow) :=
  ∀ u v s, 0 ≤ s → Tendsto (fun i => pair (a.p i) u s v) atTop (𝓝 (P u s v))

theorem orbit (ha : ∀ i, PureField (a.p i)) (hr : Zone t K) :
    ∃ P, Euclidean t K μ η P ∧ Approximates a P := by
  have hh : Tendsto (fun i => (a.p i).h) atTop (𝓝 0) :=
    squeeze_zero (fun i => (a.p i).field.le) (fun i => (a.p i).bound) a.small
  let C (i : ℕ) := field t K μ (a.p i).h
  have hc : ∀ᶠ i in atTop, Within (Expansion.B t K μ) (C i) :=
    (hh.eventually (gt_mem_nhds zero_lt_one)).mono fun i hi =>
      field_within _ _ _ ⟨(a.p i).field.le,hi.le⟩
  have he : Tendsto C atTop (𝓝 (field t K μ 0)) := (field_continuous ..).continuousAt.tendsto.comp hh
  have h0 (u : Word Cell) :
      Tendsto (fun i => pair (a.p i) u 0) atTop (𝓝 (fun v => η (u++v))) := by
    refine tendsto_pi_nhds.mpr fun v => ?_
    simp only [pair_zero]
    exact tendsto_pi_nhds.mp a.tends (u++v)
  choose P hp hi hl using fun u => extend
    (Eventually.of_forall (fun i => torus (ha i) hr u)) hc (B_pos ..)
    (field_within _ _ _ ⟨le_rfl,zero_le_one⟩) he (h0 u)
  refine ⟨P,⟨fun u v => congrFun (hi u) v,?_⟩,fun u v s hs => tendsto_pi_nhds.mp (hl u s hs) v⟩
  intro u v s hs
  rw [identical]
  exact ⟨(hp u).small _ _ hs,(hp u).deriv _ _ hs⟩

end Time

end XY.Square
