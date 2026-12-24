module

public import XXZ.Sheet.Gram.Adaptive

/-!
# Parallel unpacking by binary masks

The low bits of each widened lane define a nonnegative digit. Swapping
adjacent blocks, doubling the block length at each step, reverses all
lanes. Their sum is one modular reduction under the capacity bound.
-/

@[expose] public section

namespace SquareBand.Gram

def mask (w b n : Nat) : Nat := ((1 <<< w)-1) * spaced b n

def exchange (size copies x : Nat) : Nat :=
  let m := mask size (2*size) copies
  ((x &&& m) <<< size) ||| ((x >>> size) &&& m)

def reverseLanes (b : Nat) : Nat → Nat → Nat → Nat
  | 0, _, x => x
  | d+1, c, x => exchange (2^d*b) c (reverseLanes b d (2*c) x)

def packedLanes (w b k d z : Nat) : Packed :=
  let n := 1 <<< (b*k)
  let f := (z &&& mask w b k) % n
  let r := reverseLanes b d 1 f
  ⟨f, (r >>> ((2^d-k)*b)) % n, f % ((1 <<< b)-1)⟩

def Format.fast (g : Format) (d x : Nat) : Packed :=
  let z := widen g.width g.lane g.rank d (g.read x)
  packedLanes g.width g.lane g.rank d z

def Format.ready (g : Format) (d : Nat) : Bool :=
  0 < g.width && g.width ≤ g.lane && g.rank ≤ 2^d &&
    g.rank*(2^g.width)^2 < 2^g.lane && g.rank*(2^g.width) < (2^g.lane)-1

end SquareBand.Gram
