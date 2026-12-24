module

public import XXZ.InsertZero

/-!
# Equal masses of both endpoint-subtracted currents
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

theorem shifted_size (hw : Minimizes t K μ ω) (i j : Cell) (b : ℝ)
    (ha : ∀ L x, shiftMap L x i ≠ shiftMap L x j)
    (he : ∀ L x, A L x = jy (shiftMap L x i) (shiftMap L x j) - b • sy (shiftMap L x i)) :
    size t K μ ω A = 2 + 2*dot t K μ ω (exciter true i) (exciter true j) -
      2*b*(2*rho ω - 1) + b^2 := by
  let M := exciter true i * exciter true j
  have hp : star A * A = (1+1) + (M+M) - b • (axial j + axial j) + b^2 • (1:Spot) := by
    funext L x
    change (A L x)ᴴ * A L x = _
    rw [he,flow_shift (ha L x)]
    rfl
  have hh : star (exciter true i) = exciter true i := (drive true i).adj
  rw [size,dot,hp,dot,hh]
  simp only [M,map_add,map_sub,map_smul,smul_eq_mul,read_z hw,patch_unit hw]
  ring

theorem endpoint_size (hr : Region t K μ) (hw : AlignedState t K μ ω)
    (hη : Minimizes t K μ η) (hm : transverse η = M t K μ)
    (i j : Cell) (b : ℝ) (ha : ∀ L x, shiftMap L x i ≠ shiftMap L x j)
    (he : ∀ L x, A L x = jy (shiftMap L x i) (shiftMap L x j) - b • sy (shiftMap L x i)) :
    size t K μ (turnY ω) A = size t K μ (turnY η) A := by
  have hd := fixed hr.pos hr.upper hr.lower (turn_min hη) _ (turn_min hw.minimum)
  rw [shifted_size (turn_min hw.minimum) i j b ha he,shifted_size (turn_min hη) i j b ha he,
    transverse_contact hr hw hη hm,hd]

theorem neighbour (e : Bool) (L : ℕ) (x : Site L) :
    shiftMap L x 0 ≠ shiftMap L x (step e) := by
  simpa only [shiftMap,project_zero,add_zero] using neighbor_ne L x e

theorem left_size (hr : Region t K μ) (hw : AlignedState t K μ ω)
    (hη : Minimizes t K μ η) (hm : transverse η = M t K μ) (e : Bool) (b : ℝ) :
    size t K μ (turnY ω) (inserted false e b 0) =
    size t K μ (turnY η) (inserted false e b 0) := by
  apply endpoint_size hr hw hη hm 0 (step e) b (neighbour e)
  intro L x
  simp only [inserted,zero_smul,add_zero,Pi.sub_apply,Pi.smul_apply,ex_false,current_at,
    shiftMap,project_zero]

theorem right_size (hr : Region t K μ) (hw : AlignedState t K μ ω)
    (hη : Minimizes t K μ η) (hm : transverse η = M t K μ) (e : Bool) (b : ℝ) :
    size t K μ (turnY ω) (inserted false e 0 b) =
    size t K μ (turnY η) (inserted false e 0 b) := by
  apply endpoint_size hr hw hη hm (step e) 0 b (fun L x => (neighbour e L x).symm)
  intro L x
  simp only [inserted,zero_smul,zero_add,Pi.sub_apply,Pi.smul_apply,ex_false,current_at,
    shiftMap,project_zero,add_zero,jy_flip (neighbor_ne L x e)]

end Iso

end XY.Square.Pulse
