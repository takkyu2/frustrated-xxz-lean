module

public import XXZ.Silence

/-!
# The skew operator has no stationary part at any aligned selected state
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Selection

open Switch XY.Square.Dynamic Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

open Pulse Expansion Real
variable {t K μ : ℝ} {η : State} {A B : Spot} {q : Box t K μ}
variable {X : Type} [Fintype X] {κ : Type} [Fintype κ] {ε C z : ℝ}

variable {a : Series t K μ η} {F : ℕ → Spot}
variable {ι : Type} [Fintype ι] {u : κ → Waves a} {r : ℝ}


structure AlignedState (t K μ : ℝ) (η : State) : Prop where
  series : Nonempty (Series t K μ η)
  minimum : Minimizes t K μ η
  condensed : condensate η = (amplitude η).re^2
  nonneg : 0 ≤ (amplitude η).re

theorem AlignedState.skew (h : AlignedState t K μ η) (ht : 0 < t) (x : Cell) :
    Pulse.Silent t K μ η (Pulse.exciter false x) := by
  obtain ⟨a⟩ := h.series
  rcases h.nonneg.eq_or_lt with he|hp
  · exact a.zero_exciter ht h.minimum (by rw [h.condensed,← he]; simp) x false
  let A := Pulse.exciter false x
  have ha := Pulse.drive false x
  rw [silent_iff h.minimum ha]
  obtain ⟨F,hf⟩ := approach h.minimum ha
  obtain ⟨b,v,hs⟩ := shadow_fit a h.minimum ha.patch hf
    (lt_add_one (2 * residue t K μ A η)) (fun _ : Unit => 0)
  exact tendsto_nhds_unique (hs ()).reads
    ((shadows hs).skew_at ht h.condensed rfl hp () x)


end XY.Square.Selection
