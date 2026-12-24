module

public import J1J2.StencilToken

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

def X (q : Cell → Token) (d : Cell) :=
  add (add (q (d.1+1,d.2)) (q (d.1-1,d.2)))
    (add (q (d.1,d.2+1)) (q (d.1,d.2-1)))

def Y (q : Cell → Token) (d : Cell) :=
  add (add (q (d.1+1,d.2+1)) (q (d.1-1,d.2+1)))
    (add (q (d.1+1,d.2-1)) (q (d.1-1,d.2-1)))

def L (p : Bank) (d : Cell) :=
  add (sub (mul 4 (token p d)) (mul 2 (X (token p) d))) (Y (token p) d)

def AX (p : Bank) (d : Cell) := sub (mul 4 (L p d)) (X (L p) d)
def AY (p : Bank) (d : Cell) := sub (mul 4 (L p d)) (Y (L p) d)

def Agrees (p : Bank) (q : Cell → Token) (f : Cell → ℝ) (k : ℝ) (w : ℕ) :=
  ∀ ⦃d : Cell⦄, Within w d → price p (q d) = k * f d

theorem Agrees.hop (h : Agrees p q f k (w+1)) :
    Agrees p (X q) (Harmonic.hop f) (4*k) w := by
  intro d hd
  unfold Within at hd
  simp only [X,add_price,Harmonic.hop]
  rw [h (d:=(d.1+1,d.2)) (by unfold Within; dsimp; omega),
    h (d:=(d.1-1,d.2)) (by unfold Within; dsimp; omega),
    h (d:=(d.1,d.2+1)) (by unfold Within; dsimp; omega),
    h (d:=(d.1,d.2-1)) (by unfold Within; dsimp; omega)]
  ring

theorem Agrees.diag (h : Agrees p q f k (w+1)) :
    Agrees p (Y q) (Harmonic.diag f) (4*k) w := by
  intro d hd
  unfold Within at hd
  simp only [Y,add_price,Harmonic.diag]
  rw [h (d:=(d.1+1,d.2+1)) (by unfold Within; dsimp; omega),
    h (d:=(d.1-1,d.2+1)) (by unfold Within; dsimp; omega),
    h (d:=(d.1+1,d.2-1)) (by unfold Within; dsimp; omega),
    h (d:=(d.1-1,d.2-1)) (by unfold Within; dsimp; omega)]
  ring

theorem agrees (hp : p.Ready) (hn : 2*w ≤ p.N) :
    Agrees p (token p) Harmonic.cost 1 w := by
  intro d hd
  rw [one_mul,token_price hp hn hd]

theorem agrees_L (hp : p.Ready) (hn : 2*(w+1) ≤ p.N) :
    Agrees p (L p) (lap Harmonic.cost) 4 w := by
  intro d hd
  have ht := agrees hp hn
  rw [L,add_price,sub_price,mul_price,mul_price,Harmonic.lap,ht.hop hd,ht.diag hd,
    token_price hp (show 2*w ≤ p.N by omega) hd]
  push_cast
  ring

theorem agrees_AX (hp : p.Ready) (hn : 2*(w+2) ≤ p.N) :
    Agrees p (AX p) (tiltX (lap Harmonic.cost)) 16 w := by
  intro d hd
  rw [AX,sub_price,mul_price,(agrees_L hp hn).hop hd,
    agrees_L hp (show 2*(w+1) ≤ p.N by omega) hd,tiltX]
  push_cast
  ring

theorem agrees_AY (hp : p.Ready) (hn : 2*(w+2) ≤ p.N) :
    Agrees p (AY p) (tiltY (lap Harmonic.cost)) 16 w := by
  intro d hd
  rw [AY,sub_price,mul_price,(agrees_L hp hn).diag hd,
    agrees_L hp (show 2*(w+1) ≤ p.N by omega) hd,tiltY]
  push_cast
  ring

end Token

end Stencil
end FrustratedXXZ
