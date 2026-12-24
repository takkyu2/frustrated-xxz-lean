module

public import J1J2.StencilBill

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


/-- A joint rounding allowance of ten last-place units includes the full
interval for the unresolved high moment. -/
def Fits (p : Bank) (s : ℤ) (v : Token) (u : ℤ) :=
  let D := 160*p.D*s^2
  decide ((u-10)*D ≤ center v-radius v ∧ center v+radius v ≤ (u+10)*D)

def Close (x : ℝ) (u : ℤ) := |x - (u:ℝ)/100000000| ≤ 1/10000000

theorem Fits.close {s u : ℤ} {v : Token} {x : ℝ}
    (h : Fits p s v u) (hp : p.Ready) (hs : 0 < s)
    (he : price p v = 16*x) :
    Close (x/(s:ℝ)^2) u := by
  have hd := hp.pos
  have ht : (0:ℝ) < s := by exact_mod_cast hs
  have hr : (u-10)*(160*p.D*s^2) ≤ center v-radius v ∧
      center v+radius v ≤ (u+10)*(160*p.D*s^2) := of_decide_eq_true h
  have hl : ((u:ℝ)-10)*(160*p.D*(s:ℝ)^2) ≤ (center v:ℝ)-radius v := by
    exact_mod_cast hr.1
  have hu : (center v:ℝ)+radius v ≤ ((u:ℝ)+10)*(160*p.D*(s:ℝ)^2) := by
    exact_mod_cast hr.2
  obtain ⟨ha,hb⟩ := interval hp v
  rw [he,div_le_iff₀ (by positivity)] at ha
  rw [he,le_div_iff₀ (by positivity)] at hb
  rw [Close,abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_right _ hd
    linarith only [hl,ha]
  rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ hd
  linarith only [hu,hb]

end Token

end Stencil
end FrustratedXXZ
