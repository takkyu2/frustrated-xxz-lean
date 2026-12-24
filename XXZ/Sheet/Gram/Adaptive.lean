module

public import XXZ.Sheet.Gram.Kernel

/-!
# Short variable-width Gram rows

Groups of columns use a common digit width. A row first expands to a
natural number in the ordinary signed format of `Gram.entry`. Both row
orientations and the sum of digits are then derived from that number.
The columns represented by the expanded digits define the witness, for
every input string, irrespective of the quality of compression.
-/

@[expose] public section

namespace SquareBand.Gram

structure Run where
  count : Nat
  bits : Nat
  depth : Nat

def spaced (w n : Nat) : Nat := ((1 <<< (w*n)) - 1) / ((1 <<< w)-1)

def widen (a b n : Nat) : Nat → Nat → Nat
  | 0, x => x
  | d+1, x =>
    let k := 1 <<< d
    let copies := (n+2*k-1)/(2*k)
    let mask := ((1 <<< (a*k))-1) * spaced (2*b*k) copies
    let left := x &&& mask
    let right := (x >>> (a*k)) &&& mask
    widen a b n d (left + (right <<< (b*k)))

def expand (w : Nat) : List Run → Nat → Nat
  | [], _ => 0
  | r::rs, x =>
    let n := r.count*r.bits
    let y := widen r.bits w r.count r.depth (x % (1 <<< n))
    let c := ((1 <<< (w-1)) - (1 <<< (r.bits-1))) * spaced w r.count
    y + c + (expand w rs (x >>> n) <<< (r.count*w))

structure Format where
  width : Nat
  lane : Nat
  rank : Nat
  runs : List Run

def Format.read (g : Format) (x : Nat) : Nat := expand g.width g.runs x

def Format.pack (g : Format) (x : Nat) : Packed :=
  unpack g.width g.lane (g.read x) g.rank

def Format.capacity (g : Format) : Bool :=
  g.rank * (2^g.width)^2 < 2^g.lane

end SquareBand.Gram
