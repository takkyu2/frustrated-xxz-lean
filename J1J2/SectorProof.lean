module

public import J1J2.SectorGrid

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Sector

open Diag

variable {n : ℕ} {X : Type} [Fintype X] {m : Table X}

variable {s : Sheet} {l : List (Link n)}

theorem Accepted.cost (h : Accepted l s) {m : Table (Fin n)} (hm : m ∈ ensembles (Fin n)) :
    value l m ≤ (s.cap:ℝ) + (s.err:ℝ) * 2^n := by
  have hu := upper hm (matrix l) h.ready (s.sector ∘ code) (s.row ∘ code)
    (u:=(s.cap:ℝ)) (Nat.cast_nonneg s.err)
  rw [read hm,show Fintype.card (Config (Fin n)) = 2^n by simp [Config]] at hu
  push_cast at hu
  apply hu
  intro σ τ
  have hh : check s (code σ) (code τ) := at_code (at_code h.rows σ) τ
  rw [check,Nat.ble_eq] at hh
  let z := fee s (code σ) (code τ) + product s (code σ) (code τ)
  have he : |(z:ℝ)| ≤ (s.err:ℝ) := by
    rw [← Int.cast_abs,← Int.natCast_natAbs]
    exact_mod_cast hh
  unfold z at he
  rw [Int.cast_add,product_eq,h.fee_eq,sub_add_eq_add_sub] at he
  exact he

end Sector
end FrustratedXXZ
