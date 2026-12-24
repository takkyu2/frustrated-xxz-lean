module

public import J1J2.Turn

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Turn

open Cluster Diag

/-- Local cluster certificate with nonnegative coefficients, where the diag2 and wide2 terms enter with minus signs. -/
structure Tariff where
  h0 : ℕ
  h1 : ℕ
  hD : ℕ
  a0 : ℕ
  a1 : ℕ
  a2 : ℕ
  b0 : ℕ
  b1 : ℕ
  b2 : ℕ
  cross : ℕ
  cap : ℕ

def transitions (v : ℕ → ℕ) (k : ℕ) : List Cluster.Bond → ℕ
  | [] => 0
  | e::l => Nat.add (bif different k e then v (Cluster.change k e) else 0) (transitions v k l)

def off (u : Tariff) (v : ℕ → ℕ) (k : ℕ) :=
  u.h0 * transitions v k near0 + u.h1 * transitions v k near1 + u.hD * transitions v k diag0

def bill (u : Tariff) (k : ℕ) :=
  u.a0 * count k near0 + u.a1 * count k near1 + u.a2 * count k near2 +
  u.b0 * count k diag0 + u.b1 * count k diag1 + u.cross * count k wide1

def credit (u : Tariff) (k : ℕ) :=
  u.cap + u.b2 * count k diag2 + u.cross * count k wide2

def testRow (u : Tariff) (v : ℕ → ℕ) (k : ℕ) :=
  Nat.ble 1 (v k) && Nat.ble (off u v k + bill u k * v k) (credit u k * v k)

def rows (u : Tariff) (v : ℕ → ℕ) : ℕ → ℕ → Bool
  | 0, k => testRow u v k
  | n+1, k => rows u v n k && rows u v n (k+2^n)

variable {m : Table Node} {ω : State} {σ : Config Node} {e : Cluster.Bond}
  {v : ℕ → ℕ} {u : Tariff}

theorem combine (n k : ℕ) (a : rows u v n k = true) (b : rows u v n (k+2^n) = true) :
    rows u v (n+1) k = true := by rw [rows,a,b,Bool.and_self]

def Verified (u : Tariff) (v : ℕ → ℕ) := rows u v 12 0 = true

theorem all (a : rows u v 9 0 = true) (b : rows u v 9 512 = true)
    (c : rows u v 9 1024 = true) (d : rows u v 9 1536 = true)
    (e : rows u v 9 2048 = true) (f : rows u v 9 2560 = true)
    (g : rows u v 9 3072 = true) (h : rows u v 9 3584 = true) : Verified u v :=
  combine 11 0 (combine 10 0 (combine 9 0 a b) (combine 9 1024 c d))
    (combine 10 2048 (combine 9 2048 e f) (combine 9 3072 g h))

theorem check_row (n k i : ℕ) (hi : k ≤ i) (hh : i < k+2^n) (hb : rows u v n k = true) :
    testRow u v i = true := by
  induction n generalizing k with
  | zero =>
    rw [pow_zero] at hh
    rw [show i = k by omega]
    exact hb
  | succ n ih =>
    rw [rows,Bool.and_eq_true] at hb
    rw [pow_succ] at hh
    rcases lt_or_ge i (k+2^n) with h|h
    · exact ih k hi h hb.1
    exact ih _ h (by omega) hb.2

theorem Verified.row (h : Verified u v) (σ : Config Node) :
    1 ≤ v (Cluster.code σ) ∧ off u v (Cluster.code σ) + bill u (Cluster.code σ) * v (Cluster.code σ) ≤
        credit u (Cluster.code σ) * v (Cluster.code σ) := by
  have ht : Cluster.code σ ≤ 2^12-1 := by
    apply Nat.le_of_testBit
    intro i hi
    simp only [Cluster.code,Price.pack_bit,Bool.and_eq_true,decide_eq_true_eq] at hi
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true hi.1]
  simpa only [testRow,Bool.and_eq_true,Nat.ble_eq] using
    (check_row 12 0 _ (Nat.zero_le _) (by omega : Cluster.code σ < 0+2^12) h)

theorem Verified.pos (h : Verified u v) (σ : Config Node) : 0 < (v (Cluster.code σ) : ℝ) := by
  exact_mod_cast (show 0 < v (Cluster.code σ) from (h.row σ).1)

theorem Verified.real_row (h : Verified u v) (σ : Config Node) :
    (off u v (Cluster.code σ) : ℝ) / v (Cluster.code σ) + bill u (Cluster.code σ) ≤ credit u (Cluster.code σ) := by
  have hp := h.pos σ
  rw [← le_sub_iff_add_le,div_le_iff₀ hp,sub_mul,le_sub_iff_add_le]
  exact_mod_cast (h.row σ).2

end Turn
end FrustratedXXZ
