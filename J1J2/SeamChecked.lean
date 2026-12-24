module

public import J1J2.SeamError

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

namespace Seam

open XY Matrix Finset SquareBand
open scoped MatrixOrder

open XY.Square XY.Square.Neel

attribute [-instance] XY.Square.Selection.outcomeFintype

variable {d : Type} [Fintype d] [DecidableEq d]
variable {T : Config Row → Strip.Mat d} {p r : d → ℝ} {e δ s : ℝ}
variable {K g : ℝ} {ω : State}

def kept (T : Config Row → Strip.Mat d) (p : d → ℝ) (s : ℝ) : Table Panel :=
  table coords (Strip.density (fun x => (s^2) • Strip.run T 2 x) (diagonal p))

theorem kept_rep (hc : Strip.Check T (diagonal p) p r e δ s) :
    Rep (kept T p s) := represented _ (Strip.density_positive _ hc.input)

def tested (m : Table Panel) (U : Op Bool) (K g a : ℝ) :=
  -(∑ i, row (joined m U) K g i)/32 - (1+g)*(2+K)*(1-a^4)/4

/-- The input uses one column, while the kept path uses two columns in each
of two strips; the kernel verifies the stationary repair on both sides. -/
theorem checked (hc : Strip.Check T (diagonal p) p r e δ s)
    (hw : Minimizer (1/2) K g ω) (hk : 0 ≤ K) (hg : 0 ≤ g)
    {U : Op Bool} (hu : IsGate U) :
    tested (kept T p s) U K g (s^2*(1-e)) ≤
      2*cNN ω + K*dNN ω - g*(2*cDiag ω + K*dDiag ω) := by
  obtain ⟨V,hv,hmark⟩ := hc.realize (fun _ => false)
  have he : live V (diagonal p) none = kept T p s := by
    rw [live,kept,funext (Strip.chain_mark hmark 2)]
  rw [← he]
  exact safe hw hk hg hv hc.input hc.unitIn hu

end Seam

end FrustratedXXZ
