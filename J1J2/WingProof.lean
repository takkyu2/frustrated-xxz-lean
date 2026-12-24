module

public import J1J2.DiamondStrip
public import J1J2.Wing

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Diamond
open Sector Stencil TorusFee
namespace Ribbon

variable {ω : State} {K g c d e f Q x : ℝ}

/-- The nine sites are the middle row and the two flanking columns
of length three in the diamond, using its original site numbering. -/
def node : Fin 9 → Fin 13 := ![0,1,2,3,6,9,10,11,12]

theorem distinct : ∀ i j, node i = node j → i=j := by decide +kernel

def inclusion : Fin 9 ↪ Fin 13 := ⟨node, fun _ _ => distinct _ _⟩

def pushLink (b : Link 9) : Link 13 :=
  ⟨inclusion b.x,inclusion b.y,b.t,b.z,inclusion.injective.ne b.ne⟩

theorem restrict (l : List (Link 9)) (m : Table (Fin 13)) :
    Sector.value (l.map pushLink) m = Sector.value l (pull inclusion m) := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [Sector.value,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    rfl

/-- Convert the per-configuration allowance to the thirteen-site notation.
The total allowance is unchanged under the pullback. -/
def prices : Fold.Prices := {Wing.prices with err := Wing.prices.err / 16}

theorem accepted : Accepted (Wing.terms.map pushLink) prices := by
  intro m hm
  rw [restrict]
  have h := Wing.checked (pull_ensemble hm inclusion)
  have he : (prices.err:ℝ)*2^13 = (Wing.prices.err:ℝ)*2^9 := by
    norm_num [prices,Wing.prices]
  rw [he]
  exact h

def base : Facet := ⟨44793015841,-1775550268,-1349510995,0,5687647101⟩

set_option maxRecDepth 24000 in
set_option maxHeartbeats 45000000 in
theorem coefficients : base.Checks Blue.target (Wing.terms.map pushLink) prices := by
  constructor <;> decide +kernel

theorem support (h : TI ω) (hb : Balanced ω) :
    base.active (cNN ω) (dNN ω) (cDiag ω) (dDiag ω) (tail Blue.target (transverseKernel ω)) :=
  coefficients.control accepted h hb

end Ribbon
end Diamond
end FrustratedXXZ
