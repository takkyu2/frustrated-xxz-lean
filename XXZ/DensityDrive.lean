module

public import XXZ.Conditional
public import XXZ.MaskFace

/-!
# Number operators and longitudinal differences as cosine probes
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator


open Expansion

variable {t K μ a b c : ℝ} {w : Observer} {ω : State} {A B : Spot} {G : BulkOp}

open Polynomial Spectral

variable {p q : P} {r R ε : ℝ}

variable {d : Bool}

variable {C : Spot}

variable {η ξ : State} {x y : Cell}

open Selection

def occ (x : Cell) : Spot := letter x true * letter x false
def jump (x y : Cell) := occ x - occ y

theorem occ_drive (x : Cell) : Drive true (occ x) := by
  constructor
  · exact (PatchOp.single ..).times (PatchOp.single ..)
  · intro f L r
    rw [spread_real,smul_sum,Disk.basis_sum]
    apply Disk.Generates.sum
    intro i _
    rw [smul_smul,← Complex.coe_smul]
    exact Disk.number_gen _ _
  rw [occ,star_mul,letter_adj,letter_adj]
  rfl

theorem occ_grade (x : Cell) : Grade 0 (occ x) := by
  simpa [occ] using (Grade.single x true).times (Grade.single x false)

theorem jump_drive (x y : Cell) : Drive true (jump x y) :=
  (occ_drive x).sub (occ_drive y)

theorem jump_residue (hw : Minimizes t K μ ω) (hv : Minimizes t K μ η)
    (ha : Selection.Agrees ω η) (x y : Cell) :
    residue t K μ (jump x y) ω = residue t K μ (jump x y) η := by
  have he := ((occ_grade x).sub (occ_grade y)).full_same hw hv ha
  have hu := jump_drive x y
  exact tendsto_nhds_unique ((residue_limit hw hu.patch).congr fun n =>
    (hu.realizes hw).low_eq (hu.realizes hv) he n) (residue_limit hv hu.patch)

end XY.Square.Pulse
