module

public import XXZ.CuspZero
public import XXZ.FacetInteraction

/-!
# Isolating a directed hop inside the positive generator
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Cusp

open Finset Matrix NormedSpace Selection Pulse.Iso
open scoped ComplexOrder Matrix.Norms.Operator

variable {t K μ h β E : ℝ} {L : ℕ} {η : State}
  {q : Box t K μ} {s : Series t K μ η} {X : Type} [Fintype X]
  {A B : Op X} {i j k : Cell} {d b : Bool}

def jump (x y : X) (d : Bool) := ladder x (!d) * ladder y d

theorem jump_sum {x y : X} (hxy : x ≠ y) (d : Bool) :
    jump x y d + jump x y (!d) = hop x y + hop y x := by
  have he : jump x y true = hop y x := ladder_commute hxy _ _
  cases d
  · exact congrArg (hop x y + ·) he
  · rw [add_comm]; exact congrArg (hop x y + ·) he

open Crown Walls

theorem record_nn (ht : 0 < t) (hk : 2*t ≤ K) (m : Record L) :
    Bright ((rate t K m:ℂ) • stamp m) := by
  intro σ τ
  rw [Matrix.smul_apply,smul_eq_mul]
  refine mul_nonneg (Facet.ofReal_nn (by unfold Crown.rate; split <;> linarith)) ?_
  rw [show stamp m = localOp (some m) from rfl,local_eq]
  split <;> simp

theorem isolate (ht : 0 < t) (hk : 2*t ≤ K) (x : Site L) (b d : Bool) :
    Bright (evolution t K L - (t:ℂ) • jump x (x + project L (step b)) d) := by
  let e : Edge L := (x,b)
  let m : Record L := (e,true)
  intro σ τ
  have h := single_le_sum (f:=fun u : Record L => ((rate t K u:ℂ) • stamp u : Op (Site L)) σ τ)
    (fun u _ => record_nn ht hk u σ τ) (mem_univ m)
  rw [Matrix.sub_apply,sub_nonneg,evolution,Matrix.sum_apply]
  refine le_trans ?_ h
  change ((t:ℂ) • jump e.1 (tip e) d : Op _) σ τ ≤ ((t:ℂ) • (direct e + Walls.rotate e) : Op _) σ τ
  rw [Facet.rotate_hop,← jump_sum (show e.1 ≠ tip e from neighbor_ne _ _ _) d,
    Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,Matrix.add_apply,Matrix.add_apply]
  refine mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le ?_ (le_add_of_nonneg_right ?_))
    (Facet.ofReal_nn ht.le)
  · rw [direct,diagonal_apply]
    split_ifs <;> simp
  · exact compose (ladder_nn _ _) (ladder_nn _ _) σ τ

end XY.Square.Cusp
