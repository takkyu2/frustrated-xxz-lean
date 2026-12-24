module

public import XXZ.Model

/-!
# Spatial clustering and cell averages at any fixed period
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

/-- Factorization of all local words at large spatial separation. -/
def Clusters (ω : State) : Prop :=
  ∀ u v : Word Cell, Tendsto (fun x : Cell => ω (u ++ relabel (x + ·) v))
    cofinite (𝓝 (ω u * ω v))

/-- Invariance under both translations by the side of the fixed unit cell. -/
def Repeats (L : ℕ) (ω : State) : Prop :=
  Local ω ∧ ∀ (x : Cell) w, ω (relabel (((L+3) • x) + ·) w) = ω w

/-- Equal mixture over the cosets of the period subgroup. -/
def cellMean (L : ℕ) (ω : State) : State :=
  fun w => ∑ i : Site L, (volume L)⁻¹ • ω (relabel (((i.1.val, i.2.val) : Cell) + ·) w)

/-- Energy density evaluated over one period and minimized against all TI competitors. -/
def PeriodicMin (t K μ : ℝ) (L : ℕ) (ω : State) : Prop :=
  Repeats L ω ∧ Minimizes t K μ (cellMean L ω)

end XY.Square
