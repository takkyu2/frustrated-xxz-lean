module

public import XXZ.EndpointSize

/-!
# Local contact from the bond sandwich and its minimizing-state value
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Iso

variable {t K μ a b c v x C : ℝ} {ω η ξ : State}
  {V U : State → ℝ} {F : ℕ → State → ℝ}
  {A B : Spot} {d : Bool} {i j k : Cell}

open Selection Port

open Spectral
variable {z : ℂ} {D E : Spot}

def costOp (t : ℝ) : BulkOp :=
  (-2*t) • (∑ e : Bool, orbit (star (mate 0 (step e)) * mate 0 (step e))) +
    (4:ℝ) • base t (2*t) (4*t)

def contact (t μ : ℝ) (ω : State) : ℝ :=
  (-2*t) * (∑ e : Bool, size t (2*t) μ ω (mate 0 (step e))) +
    4 * (pressure t (2*t) μ - (μ-4*t)*rho ω)

theorem cost_local (t : ℝ) : LocalSum (costOp t) :=
  ((LocalSum.sum _ fun e _ => ((mate_drive 0 (step e)).patch.adj.times
    (mate_drive 0 (step e)).patch).extensive).real _).add ((base_local ..).real _)

theorem cost_self (t : ℝ) : star (costOp t) = costOp t := by
  have hh (A : Spot) : star (orbit (star A * A)) = orbit (star A * A) := by
    funext L
    change (orbit _ L)ᴴ = _
    rw [orbit_eq,conjTranspose_sum]
    exact sum_congr rfl fun x _ => by
      change ((A L x)ᴴ * A L x)ᴴ = _
      rw [conjTranspose_mul,conjTranspose_conjTranspose]; rfl
  simp [costOp,hh,base_self]

theorem mate_at (e : Bool) (L : ℕ) (x : Site L) :
    (star (mate 0 (step e)) * mate 0 (step e)) L x =
      (2:ℝ) • (1 + sx x * sx (x+project L (step e))) := by
  rw [show star (mate 0 (step e)) = mate 0 (step e) from (mate_drive ..).adj]
  simp only [mate,Pi.add_apply,Pi.mul_apply,ex_true,shiftMap,project_zero,add_zero,
    add_mul,mul_add,xx,(xs (neighbor_ne L x e).symm).eq,two_smul]
  abel

theorem cost_at (t : ℝ) (L : ℕ) : costOp t L =
    ∑ i, ∑ e, (-4*t) • (sx i * edge i (i+project L (step e)) * sx i) := by
  simp only [costOp,Pi.add_apply,Pi.smul_apply,Finset.sum_apply,orbit_eq,mate_at,base_iso,
    sub_self,zero_smul,add_zero,edges]
  conv_lhs =>
    lhs
    rhs
    rw [sum_comm]
  simp only [smul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun e _ => by
    rw [edge_twist (neighbor_ne L i e)]
    module

theorem read_cost {w : Observer} (hw : Minimizes t (2*t) μ ω) (ht : Tracks w ω) :
    w (costOp t) = contact t μ ω := by
  have he (e : Bool) : w (orbit (star (mate 0 (step e)) * mate 0 (step e))) =
      size t (2*t) μ ω (mate 0 (step e)) :=
    sensor_agree ((mate_drive ..).patch.adj.times (mate_drive ..).patch) hw ht
  rw [costOp,contact,map_add,map_smul,map_smul,map_sum,ht.base_eval hw.1.1.valid.conj,
    ← neg_neg (pressure t (2*t) μ),← hw.pressure]
  simp only [smul_eq_mul,he,densityEnergy]
  ring

end Iso

end XY.Square.Pulse
