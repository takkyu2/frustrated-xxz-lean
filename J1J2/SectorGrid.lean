module

public import J1J2.SectorBonds

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Sector

open Diag

variable {n : ℕ} {X : Type} [Fintype X] {m : Table X}

open SquareBand.Gram

/-- Divide the Boolean cube into subcubes so that independent checks
can be compiled separately, retaining the original row and column numbers. -/
def scan (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, i => f i
  | k+1,i => scan f k i && scan f k (i+2^k)

theorem scan_pair (f : ℕ → Bool) (k i : ℕ)
    (ha : scan f k i) (hb : scan f k (i+2^k)) : scan f (k+1) i := by
  rw [scan,ha,hb]; rfl

theorem scan_at {f : ℕ → Bool} {k i : ℕ} (h : scan f k i) {j : ℕ}
    (hl : i ≤ j) (hu : j < i+2^k) : f j := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero] at hu
    rw [show j = i by omega]
    exact h
  | succ k ih =>
    rw [scan,Bool.and_eq_true] at h
    rw [pow_succ] at hu
    rcases lt_or_ge j (i+2^k) with hp|hp
    · exact ih h.1 hl hp
    exact ih h.2 hp (by omega)

theorem at_code {f : ℕ → Bool} (h : scan f n 0) (σ : Spin n) : f (code σ) :=
  scan_at h (Nat.zero_le _) (by rw [zero_add]; exact code_lt σ)

structure Sheet where
  fmt : Format
  depth : ℕ
  sector : ℕ → ℕ
  row : ℕ → ℕ
  h : ℕ → ℤ
  b : ℕ → ℤ
  cap : ℤ
  err : ℕ

variable {s : Sheet} {l : List (Link n)}

def data (l : List (Link n)) (s : Sheet) (i : ℕ) :=
  (s.h i == hopAt l i) && (s.b i == onsite l i)

def fee (s : Sheet) (i j : ℕ) : ℤ :=
  (bif i == j then s.b i - s.cap else 0) +
    (bif active i (i ^^^ j) then s.h (i ^^^ j) else 0)

def product (s : Sheet) (i j : ℕ) : ℤ :=
  bif s.sector i == s.sector j then
    dot s.fmt.width s.fmt.lane s.fmt.rank (s.fmt.fast s.depth (s.row i))
      (s.fmt.fast s.depth (s.row j))
  else 0

def check (s : Sheet) (i j : ℕ) := Nat.ble (Int.natAbs (fee s i j + product s i j)) s.err

def block (s : Sheet) (n i : ℕ) := scan (check s i) n 0

structure Accepted (l : List (Link n)) (s : Sheet) : Prop where
  ready : s.fmt.ready s.depth
  labels : scan (data l s) n 0
  rows : scan (block s n) n 0

theorem Accepted.fee_eq (h : Accepted l s) (σ τ : Spin n) :
    (fee s (code σ) (code τ) : ℝ) =
      matrix l σ τ - (if σ = τ then (s.cap:ℝ) else 0) := by
  have hb := at_code h.labels σ
  have hh := scan_at h.labels (j:=code σ ^^^ code τ)
    (Nat.zero_le _) (by rw [zero_add]; exact xor_lt σ τ)
  simp only [data,Bool.and_eq_true,beq_iff_eq] at hb hh
  simp only [fee,matrix,Matrix.of_apply,hb.2,hh.1,Bool.cond_eq_ite,beq_iff_eq,
    injective.eq_iff]
  split_ifs <;> push_cast <;> ring

theorem product_eq (s : Sheet) (σ τ : Spin n) :
    (product s (code σ) (code τ):ℝ) =
    cut s.fmt s.depth (s.sector ∘ code) (s.row ∘ code) σ τ := by
  simp only [product,cut,Format.gram,Matrix.of_apply,Function.comp_apply,Bool.cond_eq_ite,
    beq_iff_eq]
  split <;> simp

end Sector
end FrustratedXXZ
