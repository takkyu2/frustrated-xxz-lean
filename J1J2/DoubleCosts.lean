module

public import J1J2.DoubleQuote
public import J1J2.DoubleTable

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ.Trial.Double

open XY XY.Square XY.Square.RotorBox Matrix Finset

variable {n : ℕ} {ι X : Type} [Fintype X] {e : Fin n ↪ X}
  {A B C : Op X} {u v : Bool}

variable [Fintype ι] {l k : List (Wire n)} {g f : Bipart ι X} {i : ι} {a : Wire n}
  {p q : Ratio} {r s : Rotor} {x y : Fin n}

structure Score where
  X : ℤ
  Y : ℤ
  Z : ℤ
  D : ℕ

def Recorded (p q : Ratio) (l k : List (Wire n)) (i j : Fin n) (z : Score) :=
  cost p q l k (xx i j) = z.X ∧ cost p q l k (yy i j) = z.Y ∧
  cost p q l k (zz i j) = z.Z ∧ weight p q l k = z.D

def charge (z : Score) (K t : ℝ) : ℝ :=
  (-2*t*((z.Z:ℝ)-z.Y)+K*z.X)/(4*z.D)

variable {z : Score} {L : ℕ} {g' f' : Bipart ι (Site L)} {U : Op (Site L)}
  {e' : Fin n ↪ Site L}

theorem Recorded.bare (h : Recorded p q l k x y z)
    (ha : Layout e' g' f' l k x y) (hp : p.Valid r) (hq : q.Valid s) (hn : x ≠ y)
    (hu : Tilt U 0 1) (K t : ℝ) :
    Mirror.bare t K (U *ᵥ state g' f' r s) (e' x) (e' y) = charge z K t := by
  have hr := (ha.read hp hq).turn hu
  have hm := (act_norm hu.unit _).trans (state_unit g' f' r s)
  rw [bare_read hm (e'.injective.ne hn) hr,price,price,price,h.1,h.2.1,h.2.2.1,h.2.2.2,charge]
  simp only [div_eq_mul_inv,_root_.mul_inv_rev]
  ring

structure Estimates where
  north : Score
  south : Score
  even : Score
  odd : Score

structure Invoice (p q : Ratio) (z : Estimates) : Prop where
  north : Recorded p q across1 across2 14 20 z.north
  south : Recorded p q returning1 returning2 14 20 z.south
  even : Recorded p q bright1 bright2 14 21 z.even
  odd : Recorded p q dark1 dark2 14 21 z.odd

end FrustratedXXZ.Trial.Double
