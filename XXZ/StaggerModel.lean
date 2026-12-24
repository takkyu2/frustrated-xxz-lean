module

public import XXZ.Model

/-!
# Spatial averages and staggered number correlations in the original occupation variables
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

/-- Sites of the square of side L + 3 with lower left corner (0,0). -/
def square (L : ℕ) : Finset Cell :=
  Finset.univ.map (⟨fun x : Site L => ((x.1.val : ℤ), (x.2.val : ℤ)), by
    intro x y h
    exact Prod.ext (ZMod.val_injective _ (Int.ofNat_inj.mp (congrArg Prod.fst h)))
      (ZMod.val_injective _ (Int.ofNat_inj.mp (congrArg Prod.snd h)))⟩ : Site L ↪ Cell)

/-- Character at momentum (π,π). -/
def stagger (x : Cell) : ℝ := (-1 : ℝ) ^ (x.1 + x.2)

/-- Real staggered two-point function of n − 1/2, in spin-1/2 units. -/
def checkerCorr (ω : State) (x y : Cell) : ℝ :=
  stagger x * stagger y *
    (joint ω x y - ((corr ω x x).re + (corr ω y y).re) / 2 + 1/4)

/-- Expectation of the square of the staggered average over a finite set. -/
def checkerWindow (ω : State) (F : Finset Cell) : ℝ :=
  (∑ x : F, ∑ y : F, checkerCorr ω x y) / (F.card : ℝ)^2

/-- Staggered Bragg weight. Its square-window limit is proved separately. -/
def bz (ω : State) : ℝ :=
  sInf {q | ∃ F : Finset Cell, F.Nonempty ∧ q = checkerWindow ω F}

end XY.Square
