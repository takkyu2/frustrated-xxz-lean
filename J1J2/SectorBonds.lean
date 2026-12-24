module

public import J1J2.SectorTerm

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Sector

open Diag

variable {n : ℕ} {X : Type} [Fintype X] {m : Table X}


def onsite (l : List (Link n)) (k : ℕ) := (l.map fun e => e.field k).sum

def hopAt (l : List (Link n)) (a : ℕ) := (l.map fun e => e.hopAt a).sum

def matrix (l : List (Link n)) : RealOp (Fin n) := Matrix.of fun σ τ =>
  (if σ = τ then (onsite l (code σ):ℝ) else 0) +
  (if active (code σ) (code σ ^^^ code τ) then (hopAt l (code σ ^^^ code τ):ℝ) else 0)

def value (l : List (Link n)) (m : Table (Fin n)) := (l.map (·.value m)).sum

theorem matrix_add (l : List (Link n)) (e : Link n) :
    matrix (e::l) = diagonal (fun σ => (e.field (code σ):ℝ)) + e.exchange + matrix l := by
  ext σ τ
  simp only [matrix,Link.exchange,onsite,hopAt,List.map_cons,List.sum_cons,
    Matrix.add_apply,Matrix.diagonal_apply,Matrix.of_apply,Int.cast_add]
  split_ifs <;> ring

theorem read {m : Table (Fin n)} (hm : m ∈ ensembles (Fin n)) (l : List (Link n)) :
    expect m (matrix l) = value l m := by
  induction l with
  | nil =>
    have he : matrix ([] : List (Link n)) = 0 := by ext; simp [matrix,onsite,hopAt]
    rw [he,expect_zero]
    simp [value]
  | cons e l ih =>
    rw [matrix_add,expect_add,expect_add,ih,e.motion (ensemble_family hm),e.onsite hm]
    simp only [value,List.map_cons,List.sum_cons,Link.value]
    ring

end Sector
end FrustratedXXZ
