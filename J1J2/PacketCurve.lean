module

public import J1J2.PacketBudget

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Packet

open TorusFee TorusFee.Moment Sharp Octet

variable {ω : State} {K g r c d e f x y Q : ℝ}

def gauge (x : ℝ) := 0.31+0.245*x
def ceiling (x : ℝ) := (0.238+0.05*x)*(1-x)
def frontier (K : ℝ) := ceiling (K/0.485)
def payment (x : ℝ) := 1.898*(1-x)^2+4.6933*x*(1-x)+3.1215*x^2
def excess (K g c d e f : ℝ) :=
  2*c+K*d-g*(2*e+K*f) - Trial.Double.low K g

def gain (e f x : ℝ) := 0.3589007*(e+0.485*x*f)-0.2448376*(f+0.485*x*e)
def freePart (c d e Q x : ℝ) :=
  4*gauge x*(0.035+0.22*c+0.24*e+Q-1/5000) -
    (0.3589007*(c+0.485*x*d)+0.2645295*(d+0.485*x*c)+0.0000002)

def curve (c d e f Q t u x : ℝ) :=
  freePart c d e Q x * (1-2*t*ceiling x) +
    gain e f x*(t*ceiling x-2*u*(ceiling x)^2) -
    (gauge x)^2*(0.3589007-0.05247*t*ceiling x-0.07538*u*(ceiling x)^2) -
    payment x*excess (0.485*x) (t*ceiling x) c d e f

theorem quadratic {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 1)
    (ha : 0 ≤ curve c d e f Q 0 0 x)
    (hb : 0 ≤ curve c d e f Q (1/2) 0 x)
    (hc : 0 ≤ curve c d e f Q 1 1 x) :
    0 ≤ curve c d e f Q z (z^2) x := by
  have hn : 0 ≤ 1-z := sub_nonneg.mpr hz'
  unfold curve excess Trial.Double.low at *
  linear_combination (1-z)^2 * ha + (2*z*(1-z)) * hb + z^2 * hc

theorem frontier_le (hk : 0 ≤ K) : frontier K ≤ 0.238 := by
  unfold frontier ceiling
  linarith only [show 0 ≤ K/0.485 by positivity,sq_nonneg (K/0.485)]

end Packet
end FrustratedXXZ
