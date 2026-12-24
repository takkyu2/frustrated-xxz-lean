module

public import Mathlib

/-!
# Polynomial rotations adapted to Stieltjes moment bounds
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Spectral

open Polynomial Finset

abbrev P := Polynomial ℝ
abbrev Form := P →ₗ[ℝ] ℝ

variable {a b c d r M R ε : ℝ} {p q : P} {L : Form}

def rotor (a : ℝ) : ℕ → P × P
  | 0 => (1,0)
  | n+1 =>
    let p := rotor a n
    (p.1 - C a * X * p.2, p.2 + C a * p.1)

theorem balance (a : ℝ) (n : ℕ) :
    (rotor a n).1 ^ 2 + X * (rotor a n).2 ^ 2 = (1+C (a^2)*X)^n := by
  induction n with
  | zero => simp [rotor]
  | succ n ih =>
    rw [rotor,pow_succ _ n,← ih,map_pow]
    dsimp
    ring

theorem outside (ha : 0 ≤ a) (hr : 0 < r) (n : ℕ) :
    1 + r*a^2*((n:ℝ)*((n:ℝ)-1)/2) ≤ (rotor a n).1.eval (-r) ∧
    n*a ≤ (rotor a n).2.eval (-r) := by
  induction n with
  | zero => simp [rotor]
  | succ n ih =>
    have hn : 0 ≤ (n:ℝ)*((n:ℝ)-1) := by
      cases n with
      | zero => simp
      | succ k => push_cast; ring_nf; positivity
    have h₁ : 1 ≤ (rotor a n).1.eval (-r) :=
      (le_add_of_nonneg_right (by positivity)).trans ih.1
    simp only [rotor,eval_sub,eval_add,eval_mul,eval_X,eval_C,Nat.cast_add,Nat.cast_one]
    constructor
    · linarith only [ih.1,mul_le_mul_of_nonneg_left ih.2 (mul_nonneg ha hr.le)]
    linarith only [ih.2,mul_le_mul_of_nonneg_left h₁ ha]

theorem amplify (hc : 0 < c) (hr : 0 < r) {n : ℕ} (hn : 2 ≤ n) :
    1 + r*c^2/4 ≤ (rotor (c/n) n).1.eval (-r) := by
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  refine le_trans ?_ (outside (a := c/n) (by positivity) hr n).1
  gcongr
  field_simp
  linarith

end XY.Square.Spectral
