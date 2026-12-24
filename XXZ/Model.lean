module

public import XY.Model

/-!
# Grand-canonical extended hard-core Bose–Hubbard model on the square lattice
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

/-- Occupation pair on a bond. The two number operators act on distinct sites. -/
def densityBond (L : ℕ) (x : Site L) (a : Bool) : Op (Site L) :=
  let y := x + project L (step a)
  hop x x * hop y y

/-- Nearest-neighbour repulsion operator with the coupling removed. -/
def interaction (L : ℕ) : Op (Site L) := ∑ x, ∑ a, densityBond L x a

/-- Full Fock Hamiltonian. Both sums use just the positive x and y bonds. -/
def hamiltonian (t K μ : ℝ) (L : ℕ) : Op (Site L) :=
  (∑ x, ((- (t : ℂ)) • (∑ a, (bond L x a + (bond L x a)ᴴ)) - (μ : ℂ) • hop x x)) +
    (K : ℂ) • interaction L

/-- Real expectation of the finite Hamiltonian, homogeneous of degree two in the vector. -/
def energy (t K μ : ℝ) (L : ℕ) (ψ : Wave (Site L)) : ℝ :=
  (ev ψ (hamiltonian t K μ L)).re

/-- A normalized vector minimizing the energy on the full complex unit sphere. -/
def Ground (t K μ : ℝ) (L : ℕ) (ψ : Wave (Site L)) : Prop :=
  mass ψ = 1 ∧ ∀ φ, mass φ = 1 → energy t K μ L ψ ≤ energy t K μ L φ

/-- Negative minimum energy per site, with the chemical potential included. -/
def boxPressure (t K μ : ℝ) (L : ℕ) : ℝ :=
  sSup {p | ∃ ψ, mass ψ = 1 ∧ p = -energy t K μ L ψ / volume L}

/-- A pointwise limit on all local words along growing boxes and arbitrary ground vectors. -/
def Bulk (t K μ : ℝ) (ω : State) : Prop :=
  ∃ (L : ℕ → ℕ) (ψ : ∀ n, Wave (Site (L n))), Tendsto L atTop atTop ∧
    (∀ n, Ground t K μ (L n) (ψ n)) ∧ Tendsto (fun n => inBox (L n) (ψ n)) atTop (𝓝 ω)

/-- Normalized trace against exp(−βH) on the full periodic Hilbert space. -/
def gibbs (t K μ β : ℝ) (L : ℕ) (w : Word Cell) : ℂ :=
  let R := NormedSpace.exp ((-(β : ℂ)) • hamiltonian t K μ L)
  (R * wordOp (relabel (project L) w)).trace / R.trace

/-- Real occupation product in a table of word moments. -/
def joint {X : Type} (m : Word X → ℂ) (x y : X) : ℝ :=
  (m [(x,true),(x,false),(y,true),(y,false)]).re

/-- Interaction energy per site, divided by K, with its value specified also at K = 0. -/
def pairs (ω : State) : ℝ := ∑ a, joint ω 0 (step a)

/-- Energy per site in a translation-invariant state, including both bond directions. -/
def densityEnergy (t K μ : ℝ) (ω : State) : ℝ :=
  -2 * t * (∑ a, (corr ω 0 (step a)).re) - μ * rho ω + K * pairs ω

/-- A minimum of the energy density over all translation-invariant states. -/
def Minimizes (t K μ : ℝ) (ω : State) : Prop :=
  TI ω ∧ ∀ η, TI η → densityEnergy t K μ ω ≤ densityEnergy t K μ η

/-- Supremum of minus the energy density over translation-invariant states. -/
def pressure (t K μ : ℝ) : ℝ := sSup {p | ∃ ω, TI ω ∧ p = -densityEnergy t K μ ω}

/-- Midpoint criterion for an extreme point of the convex set of minimizers. -/
def Extremal (t K μ : ℝ) (ω : State) : Prop :=
  Minimizes t K μ ω ∧ ∀ η ξ, Minimizes t K μ η → Minimizes t K μ ξ →
    (∀ w, ω w = (η w + ξ w) / 2) → η = ξ

/-- Contact term minus the zero-temperature imaginary-frequency
paramagnetic response of the uniform Peierls current, per lattice site. -/
def kubo (t K μ : ℝ) (a : Bool) (ν : ℝ) (L : ℕ) (ψ : Wave (Site L)) : ℝ :=
  let H := hamiltonian t K μ L - (energy t K μ L ψ : ℂ) • (1 : Op (Site L))
  let R := H * (H ^ 2 + ((ν : ℂ) ^ 2) • (1 : Op (Site L)))⁻¹
  let J := current t L a
  (2 * t * (ev ψ (∑ x, bond L x a)).re - 2 * (ev (J.mulVec ψ) R).re) / volume L

/-- Volume first, at each strictly positive imaginary frequency. -/
def Optical (t K μ : ℝ) (a : Bool) (D : ℝ) : Prop :=
  ∃ k : ℝ → ℝ, (∀ ν, 0 < ν → ∀ ε, 0 < ε →
    ∀ᶠ L in atTop, ∀ ψ, Ground t K μ L ψ → |kubo t K μ a ν L ψ - k ν| < ε) ∧
    Tendsto k (𝓝[>] 0) (𝓝 D)

/-- Infimum of all optical limits. Use only with an existence theorem. -/
def drude (t K μ : ℝ) (a : Bool) : ℝ := sInf {D | Optical t K μ a D}

/-- Derivative of the pressure in the chemical potential at fixed hopping. -/
def filling (t K μ : ℝ) : ℝ := deriv (pressure t K) μ

/-- Finite-site order parameter along the real transverse direction. -/
def transverse (ω : State) : ℝ := (ω [(0,false)] + ω [(0,true)]).re

/-- Maximum transverse moment among one-cell translation invariant minimizers. -/
def M (t K μ : ℝ) : ℝ := sSup {m | ∃ ω, Minimizes t K μ ω ∧ m = transverse ω}

/-- The spin exchange, anisotropy and dimensionless field. -/
def J (t : ℝ) : ℝ := 2 * t
def delta (t K : ℝ) : ℝ := K / J t
def u (t K μ : ℝ) : ℝ := (μ - 2 * K) / J t

/-- Exchange, interaction and chemical potential, with the product topology. -/
abbrev Parameters := ℝ × ℝ × ℝ
def magnetization (z : Parameters) := M z.1 z.2.1 z.2.2
def easyPlane : Set Parameters := {z | 0 < z.1 ∧ |z.2.1| < 2 * z.1}
def ordered : Set Parameters := {z | z ∈ easyPlane ∧ 0 < magnetization z}

/-- Saturation interval when K > −2t. -/
def band (t K : ℝ) := Set.Ioo (-4 * t) (4 * K + 4 * t)

end XY.Square
