module

public import J1J2.FoldPartition

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Fold

open Sector Diag

variable {α β : Type} {P : α → Prop} {Q : β → Prop} {ε : ℝ}

open SquareBand

theorem Positive.outer (y : α → ℝ) : Positive fun i j => y i*y j := by
  intro X _ m hm v f
  apply (corr_nonneg hm fun i => v i*y (f i)).trans_eq
  unfold Sector.expect
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [Matrix.of_apply]
  ring

variable {F : Gram.Format} {d : ℕ}

def scalar (F : Gram.Format) (d i j : ℕ) :=
  Gram.dot F.width F.lane F.rank (F.fast d i) (F.fast d j)

theorem Positive.gram (hf : F.ready d) (a : α → ℕ) :
    Positive fun i j => (scalar F d (a i) (a j) : ℝ) := by
  simp only [scalar,Gram.Format.dot_eq hf,Int.cast_sum,Int.cast_mul]
  exact Positive.finite (range F.rank)
    (fun k i j => (Gram.entry F.width (F.raw d (a i)) k:ℝ) *
      (Gram.entry F.width (F.raw d (a j)) k:ℝ))
    (fun k _ => Positive.outer fun i => (Gram.entry F.width (F.raw d (a i)) k:ℝ))

def test (A : ℕ → ℕ → ℤ) (F : Gram.Format) (d : ℕ) (a : ℕ → ℕ) (e i j : ℕ) :=
  Nat.ble (A i j - scalar F d (a i) (a j)).natAbs e

theorem Close.gram {A : ℕ → ℕ → ℤ} (hf : F.ready d) (a : ℕ → ℕ) {e b : ℕ}
    (hA : ∀ i j, i < b → j < b → A i j = A j i)
    (ht : ∀ i j, i < b → j ≤ i → test A F d a e i j) :
    Close (· < b) A e := by
  refine ⟨fun i j => (scalar F d (a i) (a j) : ℝ),Positive.gram hf a,?_⟩
  have hh (i j) (hi : i < b) (hj : j ≤ i) :
      |(A i j:ℝ)-(scalar F d (a i) (a j):ℝ)| ≤ (e:ℝ) := by
    have hx := ht i j hi hj
    rw [test,Nat.ble_eq] at hx
    rw [← Int.cast_sub,← Int.cast_abs,← Int.natCast_natAbs]
    exact_mod_cast hx
  intro i j hi hj
  change |(A i j:ℝ)-(scalar F d (a i) (a j):ℝ)| ≤ (e:ℝ)
  rcases le_total j i with h|h
  · exact hh _ _ hi h
  have hs : scalar F d (a i) (a j) = scalar F d (a j) (a i) := by
    simp only [scalar,Gram.Format.dot_eq hf]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [hA i j hi hj,hs]
  exact hh _ _ hj h

end Fold
end FrustratedXXZ
