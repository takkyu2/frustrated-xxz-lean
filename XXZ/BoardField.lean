module

public import XXZ.BoardBase
public import XXZ.ChessZero

/-!
# Staggered source and imaginary diagonal drives in the rotated coordinates
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Axis

open Disk Neel Time CellOrder

variable {X : Type} [Fintype X] {L : ℕ} {U : Op (Site L)}
  {t K a b c s r ε δ : ℝ} {x y : Cell} {A B : Spot}
  {w : Observer} {ω η : State} {V : State → ℝ}


theorem fluct_eq (L : ℕ) (i : Site L) (x : Cell) :
    fluct x L i = (1/2:ℂ) • vertical (i+project L x) := by
  simp only [fluct,occ,letter,shiftMap,Pi.sub_apply,Pi.smul_apply,Pi.mul_apply,
    Pi.one_apply,vertical,two_smul,hop,← Complex.coe_smul]
  push_cast
  module

theorem Bridge.fluctuate (h : Bridge U) (i : Site L) (x : Cell) :
    act U (fluct x L i) = ((color L (i+project L x) : ℂ)/2) • Wsite (i+project L x) := by
  rw [fluct_eq,act_smul,h.turn,smul_smul]
  congr 1
  ring

def board := spread color (fluct 0)

theorem board_local : LocalSum board := by
  apply (fluct_patch _).withMask
  exact fun L i => le_of_sq_le_sq (by rw [sq_abs,pow_two,color_unit]; norm_num) zero_le_one

theorem fluct_self (x : Cell) : star (fluct x) = fluct x := by
  simp only [fluct,occ,star_sub,star_smul,star_trivial,star_one,star_mul,letter_adj,
    Bool.not_true,Bool.not_false]

theorem board_self : star board = board := by rw [board,spread_adj,fluct_self]

theorem Bridge.board_eq (h : Bridge U) :
    act U (board L) = (1/2:ℂ) • ∑ i : Site L, Wsite i := by
  rw [board,spread_real,XY.act_sum,smul_sum]
  apply sum_congr rfl
  intro i _
  rw [← Complex.coe_smul,act_smul,h.fluctuate,project_zero,add_zero,smul_smul,
    ← mul_div_assoc,← Complex.ofReal_mul,color_unit,Complex.ofReal_one]

theorem Bridge.field (h : Bridge U) {z : ℂ} (hz : 0 ≤ z.re) :
    Generates (changeBasis (act U (z • board L))) := by
  rw [act_smul,h.board_eq,smul_smul,smul_sum,basis_sum]
  exact Generates.sum _ fun i _ => Wsite_gen i (by simp [Complex.mul_re]; positivity)

def Permitted (G : BulkOp) :=
  ∀ (L : ℕ) {U : Op (Site L)}, Bridge U → ∀ r : ℝ,
    Generates (changeBasis (act U (r • G L)))

variable {G H : BulkOp}

theorem Permitted.zero : Permitted 0 := by
  intro L U h r
  simpa [act,changeBasis] using generates_zero (X := Site L)

theorem Permitted.real (h : Permitted G) (s : ℝ) : Permitted (s • G) := by
  intro L U hu r
  simpa only [Pi.smul_apply,smul_smul] using h L hu (r*s)

theorem Permitted.add (h : Permitted G) (k : Permitted H) : Permitted (G+H) := by
  intro L U hu r
  rw [Pi.add_apply,smul_add,act_add,basis_add]
  exact (h L hu _).add (k L hu _)

theorem Permitted.sum {ι : Type} {F : ι → BulkOp} (s : Finset ι)
    (h : ∀ i ∈ s, Permitted (F i)) : Permitted (∑ i ∈ s, F i) := by
  intro L U hu r
  rw [Finset.sum_apply,smul_sum,XY.act_sum,basis_sum]
  exact Generates.sum _ fun i hi => h i hi L hu _

theorem permit (f : Mask) (x : Cell) : Permitted (spread f (Complex.I • fluct x)) := by
  intro L U h r
  rw [spread_real,smul_sum,XY.act_sum,basis_sum]
  apply Generates.sum
  intro i _
  simp only [Pi.smul_apply,← Complex.coe_smul,smul_smul,act_smul,h.fluctuate]
  exact Wsite_gen _ (by simp [Complex.mul_re])

end Axis

end XY.Square.Pulse
