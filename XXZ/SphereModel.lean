module

public import XXZ.PeriodModel
public import XXZ.PhaseModel
public import XXZ.StaggerModel

/-!
# Néel directions and physical spin rotations in occupation variables
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

/-- The ordinary Euclidean unit sphere, using complex coordinates for the transverse plane. -/
abbrev Direction := {p : ℂ × ℝ // ‖p.1‖^2 + p.2^2 = 1}

/-- Sign reversal of the transverse components on one sublattice. -/
def checkerGauge (ω : State) : State := fun w => (w.map (fun p => (stagger p.1 : ℂ))).prod * ω w

/-- Rotation in the real spin plane with half-angle coordinates (a,b) in the antiferromagnetic gauge. -/
def yRotation (a b : ℝ) (ω : State) : State := fun w =>
  w.foldr (fun p (f : State → ℂ) m =>
    (a:ℂ)^2 * f (fun u => m (p :: u)) - (b:ℂ)^2 * f (fun u => m ((p.1,!p.2) :: u)) +
    (a:ℂ)*b * (f m - 2 * f (fun u => m ((p.1,true) :: (p.1,false) :: u)))) (fun m => m []) ω

/-- The orbit of a state with real transverse polarization. -/
def spinOrbit (η : State) : Set State :=
  {ω | ∃ (a b : ℝ) (z : Circle), a^2+b^2=1 ∧
    ω = numberRotation (checkerGauge (yRotation a b (checkerGauge η))) z}

/-- Connected spatial correlation goes to zero, without averaging over the parity of displacement. -/
def SpatialCluster (ω : State) : Prop :=
  ∀ u v : Word Cell, Tendsto (fun x : Cell => ω (u ++ relabel (x+·) v) -
    ω u * ω (relabel (x+·) v)) cofinite (𝓝 0)

/-- Midpoint extremality within the states allowed by a fixed period. -/
def PeriodicExtreme (t K μ : ℝ) (L : ℕ) (ω : State) : Prop :=
  PeriodicMin t K μ L ω ∧ ∀ η ξ, PeriodicMin t K μ L η → PeriodicMin t K μ L ξ →
    (∀ w, ω w = (η w + ξ w) / 2) → η = ξ

/-- Barycentre of all word moments against one probability measure on the sphere. -/
def neelMixture (F : Direction → State) (p : MeasureTheory.ProbabilityMeasure Direction) : State :=
  fun w => ∫ d, F d w ∂(p : MeasureTheory.Measure Direction)

end XY.Square
