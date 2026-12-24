module

public import XXZ.ClusterInput

/-!
# Row inequalities for a twelve-site patch with 4096 occupations
-/

@[expose] public section
namespace XY.Square.Cluster

abbrev Node := Fin 12
abbrev Bond := Node × Node

def near2 : List Bond := [(0,1),(2,6),(5,9),(10,11)]
def near1 : List Bond := [(0,3),(1,4),(2,3),(4,5),(6,7),(7,10),(8,9),(8,11)]
def diag1 : List Bond := [(0,4),(2,7),(3,1),(4,9),(6,3),(7,11),(8,5),(10,8)]
def wide2 : List Bond := [(0,5),(1,9),(2,1),(2,10),(6,0),(6,11),(10,9),(11,5)]
def wide1 : List Bond := [(0,8),(2,8),(3,9),(3,11),(6,4),(7,1),(7,5),(10,4)]
def diag2 : List Bond := [(1,5),(2,0),(6,10),(11,9)]
def near0 : List Bond := [(3,4),(3,7),(4,8),(7,8)]
def diag0 : List Bond := [(3,8),(7,4)]

def different (k : Nat) (e : Bond) : Bool :=
  Bool.xor (Nat.testBit k e.1.val) (Nat.testBit k e.2.val)

def change (k : Nat) (e : Bond) : Nat :=
  Nat.xor (Nat.xor k (Nat.shiftLeft 1 e.1.val)) (Nat.shiftLeft 1 e.2.val)

def steps (k : Nat) : List Bond → Nat
  | [] => 0
  | e::l => Nat.add (bif different k e then witness (change k e) else 0) (steps k l)

def count (k : Nat) : List Bond → Nat
  | [] => 0
  | e::l => Nat.add (bif different k e then 1 else 0) (count k l)

def hops (k : Nat) := 96 * steps k near0 + 52 * steps k near1

def increase (k : Nat) :=
  113 * count k near0 + 40 * count k near1 + 7 * count k near2 +
  40 * count k diag0 + 21 * count k wide1

def decrease (k : Nat) :=
  count k diag1 + 18 * count k diag2 + 21 * count k wide2

def test (k : Nat) :=
  Nat.ble 1 (witness k) &&
  Nat.ble (2 * (hops k + increase k * witness k)) ((1943 + 2 * decrease k) * witness k)

def batch : Nat → Nat → Bool
  | 0, k => test k
  | n+1, k => batch n k && batch n (k+2^n)

set_option maxRecDepth 4096
set_option maxHeartbeats 200000000

theorem row0 : batch 9 0 = true := by decide +kernel

theorem row1 : batch 9 512 = true := by decide +kernel

theorem row2 : batch 9 1024 = true := by decide +kernel

theorem row3 : batch 9 1536 = true := by decide +kernel

theorem row4 : batch 9 2048 = true := by decide +kernel

theorem row5 : batch 9 2560 = true := by decide +kernel

theorem row6 : batch 9 3072 = true := by decide +kernel

theorem row7 : batch 9 3584 = true := by decide +kernel

theorem link (n k : Nat) (a : batch n k = true) (b : batch n (k+2^n) = true) :
    batch (n+1) k = true := by rw [batch,a,b,Bool.and_self]

theorem allRows : batch 12 0 = true :=
  link 11 0 (link 10 0 (link 9 0 row0 row1) (link 9 1024 row2 row3))
    (link 10 2048 (link 9 2048 row4 row5) (link 9 3072 row6 row7))

end XY.Square.Cluster
