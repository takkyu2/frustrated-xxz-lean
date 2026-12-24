module

public import J1J2.PolarPrice

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace TorusFee

open Sharp

variable {L : ℕ} {ω : State} {K g b a d f x y w t R : ℝ} {U V W D : ℝ → ℝ → ℝ}

open Moment

variable {Q T : ℝ → ℝ → ℝ} {X Y Z P B H z A S : ℝ}

structure Ledger (U V T Q : ℝ → ℝ → ℝ) (X Y Z P B H : ℝ) : Prop where
  primary : Sums (takeGrid U) X
  first : Sums (takeGrid fun x y => U x y*x) Y
  side : Sums (takeGrid fun x y => U x y*y) Z
  second : Sums (takeGrid V) P
  deduct : Sums (takeGrid (rebate T Q)) B
  square : Sums (takeGrid (quadratic Q)) H

def paid (K g c d e f X Y Z P B H : ℝ) :=
  (c+K*d-g*(e+K*f))*X+(d+K*c)*Y+g*(f+K*e)*Z+(P-g*B-g^2*H)/(1-2*g)

theorem Ledger.sums (h : Ledger U V T Q X Y Z P B H) (hb : Balanced ω) :
    Sums (takeGrid (fun x y => U x y * radial ω K g x y + corrected g V T Q x y))
      (paid K g (cNN ω) (dNN ω) (cDiag ω) (dDiag ω) X Y Z P B H) := by
  let c := cNN ω
  let d := dNN ω
  let e := cDiag ω
  let f := dDiag ω
  let s := 1/(1-2*g)
  have hh := (((((h.primary.scale (c+K*d-g*(e+K*f))).add
    (h.first.scale (d+K*c))).add (h.side.scale (g*(f+K*e)))).add
    (h.second.scale s)).add (h.deduct.scale (-(s*g)))).add
    (h.square.scale (-(s*g^2)))
  apply hh.congr
  · intro u v
    dsimp only [takeGrid]
    rw [radial_eq hb]
    unfold costScalar c d e f corrected s
    ring
  unfold paid c d e f s
  ring

theorem Ledger.bound (h : Ledger U V T Q X Y Z P B H)
    (h1 : Pairing U V W R) (h2 : Pairing V Q T S) (hW : Contact W z A)
    (hk : 0 ≤ K) (hg : 0 ≤ g) (hu : g < 1/2)
    (hw : Minimizer (1/2) K g ω) (hb : Balanced ω)
    (hR : Tendsto (read W (transverseKernel ω)) atTop (𝓝 t)) :
    4*(t-z*bx ω) ≤ paid K g (cNN ω) (dNN ω) (cDiag ω) (dDiag ω) X Y Z P B H :=
  h1.covered hW (quotient_price hg hu) hk hg hu hw hR (h2.covers hg hu) (h.sums hb)

end TorusFee
end FrustratedXXZ
