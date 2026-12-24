module

public import XXZ.Model

/-!
# Imaginary-time evolution in the infinite lattice by the local Heisenberg equations
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

abbrev timeIndex := Unit ⊕ Bool ⊕ Bool ⊕ Bool × Bool
abbrev timeWeights := timeIndex → ℂ

def timeShape : timeIndex → Word Cell
  | .inl _ => [(0,true),(0,false)]
  | .inr (.inl b) => [(0,b)]
  | .inr (.inr (.inl k)) => [(0,true),(0,false),(step k,true),(step k,false)]
  | .inr (.inr (.inr (k,false))) => [(0,true),(step k,false)]
  | .inr (.inr (.inr (k,true))) => [(step k,true),(0,false)]

def timeSupport (i : timeIndex) : Finset Cell := ((timeShape i).map Prod.fst).toFinset

def timeField (t K μ h : ℝ) : timeWeights
  | .inl _ => -(μ:ℂ)
  | .inr (.inl _) => -(h:ℂ)
  | .inr (.inr (.inl _)) => K
  | .inr (.inr (.inr _)) => -(t:ℂ)

def timeHit (u : Cell) (i : timeIndex) (a : Cell) := relabel (u-a + ·) (timeShape i)
/-- Commutator against a single ladder operator, evaluated by an arbitrary word functional. -/
def timeSingle (c : timeWeights) (f : State) (z : Cell × Bool) :=
  ∑ i, c i * ∑ a ∈ timeSupport i, (f (timeHit z.1 i a ++ [z]) - f (z :: timeHit z.1 i a))

/-- Leibniz rule on the free word algebra. -/
def timeLayer (c : timeWeights) (f : State) : State := fun w =>
  List.rec (motive := fun _ : Word Cell => State → ℂ) (fun _ => 0)
    (fun z v L m => timeSingle c (fun a => m (a++v)) z + L (fun a => m (z::a))) w f

/-- A bounded solution of the imaginary-time equations on all local words. -/
def Euclidean (t K μ : ℝ) (ω : State) (F : Word Cell → ℝ → State) : Prop :=
  (∀ u v, F u 0 v = ω (u++v)) ∧ ∀ u v s, 0 ≤ s →
    ‖F u s v‖ ≤ 1 ∧ HasDerivWithinAt (fun r => F u r v)
      (-timeLayer (timeField t K μ 0) (F u s) v) (Set.Ici 0) s

/-- Existence of the full two-sided word table and clustering at positive imaginary times. -/
def TimeCluster (t K μ : ℝ) (ω : State) : Prop :=
  ∃ F, Euclidean t K μ ω F ∧ ∀ u v, Tendsto (fun s => F u s v) atTop (𝓝 (ω u * ω v))

end XY.Square
