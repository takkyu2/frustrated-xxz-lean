module

public import J1J2.StencilWeights

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Stencil

open TorusFee TorusFee.Harmonic

variable {r n m w : ℕ} {B t : ℤ}

variable {width : ℕ} {a b : Stacks} {c : Samples} {s : ℝ} {ω : State}

namespace Token

variable {d : Cell} {p : Bank} {q : Cell → Token} {f : Cell → ℝ} {k : ℝ}


def addUp (g : ℕ → Token) : ℕ → Token
  | 0 => zero
  | n+1 => add (addUp g n) (g n)

theorem price_sum (p : Bank) (g : ℕ → Token) (n : ℕ) :
    price p (addUp g n) = ∑ i : Fin n, price p (g i.val) := by
  induction n with
  | zero => simp [addUp,zero_price]
  | succ n h =>
    rw [addUp,add_price,Fin.sum_univ_castSucc,h]
    rfl

def record (w : ℕ) (c : Samples) (q : Cell → Token) :=
  addUp (fun j => mul (c j) (q (ray w j))) (Slots w)

theorem within_ray (i : Fin (Slots w)) : Within w (ray w i.val) := by
  have hw : 0 < span w := by unfold span; omega
  have ha := (Nat.div_lt_iff_lt_mul hw).mpr i.isLt
  have hb := Nat.mod_lt i.val hw
  have ha' : (0 : ℤ) ≤ ((i.val / span w:ℕ):ℤ) := Int.natCast_nonneg _
  have hb' : (0 : ℤ) ≤ ((i.val % span w:ℕ):ℤ) := Int.natCast_nonneg _
  unfold Within ray
  dsimp
  unfold span at *
  omega

theorem Agrees.record_eq (h : Agrees p q f k w) (c : Samples) :
    price p (record w c q) = k * weigh w c f := by
  rw [record,price_sum,weigh,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_price,h (within_ray i)]
  ring

def main (p : Bank) (w : ℕ) (c : Samples) := mul 16 (record w c (token p))
def side (p : Bank) (w : ℕ) (c : Samples) := mul 4 (record w c (X (token p)))
def far (p : Bank) (w : ℕ) (c : Samples) := mul 4 (record w c (Y (token p)))
def mixed (p : Bank) (w : ℕ) (b c : Samples) :=
  sub (mul 8 (record w b (L p))) (record w c (AX p))
def extra (p : Bank) (w : ℕ) (c : Samples) := record w c (AY p)

theorem main_eq (hp : p.Ready) (hn : 2*(w+2) ≤ p.N) (c : Samples) :
    price p (main p w c) = 16*weigh w c Harmonic.cost := by
  rw [main,mul_price,(agrees hp (show 2*w ≤ p.N by omega)).record_eq]
  push_cast
  ring

theorem side_eq (hp : p.Ready) (hn : 2*(w+2) ≤ p.N) (c : Samples) :
    price p (side p w c) = 16*weigh w c (hop Harmonic.cost) := by
  rw [side,mul_price,(agrees hp (show 2*(w+1) ≤ p.N by omega)).hop.record_eq]
  push_cast
  ring

theorem far_eq (hp : p.Ready) (hn : 2*(w+2) ≤ p.N) (c : Samples) :
    price p (far p w c) = 16*weigh w c (diag Harmonic.cost) := by
  rw [far,mul_price,(agrees hp (show 2*(w+1) ≤ p.N by omega)).diag.record_eq]
  push_cast
  ring

theorem mixed_eq (hp : p.Ready) (hn : 2*(w+2) ≤ p.N) (b c : Samples) :
    price p (mixed p w b c) =
      16*(2*weigh w b (lap Harmonic.cost)-weigh w c (tiltX (lap Harmonic.cost))) := by
  rw [mixed,sub_price,mul_price,(agrees_L hp (show 2*(w+1) ≤ p.N by omega)).record_eq,
    (agrees_AX hp hn).record_eq]
  push_cast
  ring

theorem extra_eq (hp : p.Ready) (hn : 2*(w+2) ≤ p.N) (c : Samples) :
    price p (extra p w c) = 16*weigh w c (tiltY (lap Harmonic.cost)) :=
  (agrees_AY hp hn).record_eq c

end Token

end Stencil
end FrustratedXXZ
