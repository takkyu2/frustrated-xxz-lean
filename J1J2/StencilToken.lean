module

public import J1J2.StencilCharge
public import J1J2.MomentDigits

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

/-- Scaled integer numerators representing a short-range moment, a second moment, and a high diagonal term. -/
structure Token where
  a : ℤ
  b : ℤ
  c : ℤ
deriving DecidableEq

namespace Token

def zero : Token := ⟨0,0,0⟩
def add (p q : Token) : Token := ⟨p.a+q.a,p.b+q.b,p.c+q.c⟩
def sub (p q : Token) : Token := ⟨p.a-q.a,p.b-q.b,p.c-q.c⟩
def mul (k : ℤ) (p : Token) : Token := ⟨k*p.a,k*p.b,k*p.c⟩

open Moment

def price (p : Bank) (v : Token) :=
  ((v.a:ℝ)*entry 0 0 + (v.b:ℝ)*entry 2 0 + (v.c:ℝ)*coef p.N p.N) / p.D

variable (p : Bank) (f g : Token) (k : ℤ)

theorem add_price : price p (add f g) = price p f + price p g := by
  unfold price add
  push_cast
  ring

theorem sub_price : price p (sub f g) = price p f - price p g := by
  unfold price sub
  push_cast
  ring

theorem mul_price : price p (mul k f) = (k:ℝ)*price p f := by
  unfold price mul
  push_cast
  ring

theorem zero_price : price p zero = 0 := by simp [price,zero]

def token (d : Cell) : Token :=
  let i := (d.1+d.2).natAbs
  let j := (d.1-d.2).natAbs
  ⟨p.a i j,p.b i j,p.c i j⟩

def Within (w : ℕ) (d : Cell) := d.1.natAbs ≤ w ∧ d.2.natAbs ≤ w

theorem token_price {p : Bank} (hp : p.Ready) (hn : 2*w ≤ p.N) {d : Cell} (hd : Within w d) :
    price p (token p d) = Harmonic.cost d := by
  have hi : (d.1+d.2).natAbs ≤ p.N := by unfold Within at hd; omega
  have hj : (d.1-d.2).natAbs ≤ p.N := by unfold Within at hd; omega
  change p.valueAt (coef p.N p.N) (d.1+d.2).natAbs (d.1-d.2).natAbs / p.D = _
  rw [hp.eq hi hj,mul_div_cancel_right₀ _ hp.pos.ne']
  change coef (d.1+d.2).natAbs (d.1-d.2).natAbs =
    (coef (d.1+d.2).natAbs (d.1-d.2).natAbs + coef (d.1-d.2).natAbs (d.1+d.2).natAbs)/2
  rw [symm_coef (d.1-d.2).natAbs]
  ring

def center (v : Token) := 1285764497*v.a + 747951965*v.b
def radius (v : Token) := 2*|v.a| + 2*|v.b| + 1285764499*|v.c|

theorem interval {p : Bank} (h : p.Ready) (v : Token) :
    ((center v:ℝ)-radius v)/(1000000000*p.D) ≤ price p v ∧
    price p v ≤ ((center v:ℝ)+radius v)/(1000000000*p.D) := by
  have ha : |1000000000 * entry 0 0 - 1285764497| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith only [base00]
  have hb : |1000000000 * entry 2 0 - 747951965| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith only [base10]
  have hc : |1000000000 * coef p.N p.N| ≤ 1285764499 := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1000000000)]
    linarith only [coef_le p.N p.N,base00]
  have hh (k : ℤ) {a b : ℝ} (he : |a| ≤ b) :
      -(b*|(k:ℝ)|) ≤ a*k ∧ a*k ≤ b*|(k:ℝ)| := by
    rw [← abs_le,abs_mul]
    exact mul_le_mul_of_nonneg_right he (abs_nonneg _)
  have hd := h.pos
  unfold center radius price
  push_cast
  constructor
  · rw [← div_div,div_le_div_iff_of_pos_right hd,div_le_iff₀ (by norm_num)]
    linarith only [hh v.a ha,hh v.b hb,hh v.c hc]
  rw [← div_div,div_le_div_iff_of_pos_right hd,le_div_iff₀ (by norm_num)]
  linarith only [hh v.a ha,hh v.b hb,hh v.c hc]

end Token

end Stencil
end FrustratedXXZ
