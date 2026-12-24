module

/-!
# Packed Gram arithmetic

The payload of a row is a single natural number, in little-endian base
2^w with bias 2^(w-1). The expanded record is derived from the payload.
The scalar product is the central digit of one convolution, with the two
linear terms and the constant term of the bias corrected exactly.
-/

@[expose] public section

namespace SquareBand.Gram

structure Packed where
  forward : Nat
  backward : Nat
  total : Nat

def unpack (w b x : Nat) : Nat → Packed
  | 0 => ⟨0, 0, 0⟩
  | n + 1 =>
    let y := (x >>> (w * n)) % (2 ^ w)
    let p := unpack w b x n
    ⟨p.forward + (y <<< (b * n)), y + (p.backward <<< b), y + p.total⟩

def central (b k : Nat) (p q : Packed) : Nat :=
  ((p.forward * q.backward) >>> (b * (k - 1))) % (2 ^ b)

def dot (w b k : Nat) (p q : Packed) : Int :=
  let c := 2 ^ (w - 1)
  Int.ofNat (central b k p q + k * c * c) - Int.ofNat (c * (p.total + q.total))

def rowSq (w b k : Nat) (p : Packed) : List Packed → Nat
  | [] => 0
  | q :: l => (dot w b k p q).natAbs ^ 2 + rowSq w b k p l

def frobenius (w b k : Nat) : List Packed → Nat
  | [] => 0
  | p :: l => (dot w b k p p).natAbs ^ 2 + 2 * rowSq w b k p l + frobenius w b k l

def score (w b k : Nat) (rows : List Nat) : Nat :=
  frobenius w b k (rows.map fun x => unpack w b x k)

end SquareBand.Gram
