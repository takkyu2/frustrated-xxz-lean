module

public import J1J2.BlendOrbit

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Blend

variable {I : Type} [Fintype I] {K g c d e f : ℝ} {ω : State}


/-- Certificate cubic in (η, g) and affine in the four short-distance correlations,
with the factor 1 - 2g already clearing the infrared denominator. -/
structure Card where
  u : Row
  a : Row
  b : Row
  ab : Row
  bb : Row
  abb : Row
deriving DecidableEq

structure Point where
  k : ℤ
  g : ℤ
  data : Card

def rangeUnit : ℤ := 3000000

def Point.anis (p : Point) := (p.k:ℝ)/3000000
def Point.ratio (p : Point) := (p.g:ℝ)/3000000

def Card.value (p : Card) (K g y c d e f : ℝ) :=
  p.u.read c d e f + K*p.a.read c d e f + g*p.b.read c d e f +
    K*g*p.ab.read c d e f + g*y*p.bb.read c d e f + K*g*y*p.abb.read c d e f

def Card.fill (p : Card) (i j k : Point) :=
  (p.u.byInt (rangeUnit^3)).plus <|
  (p.a.byInt (i.k*rangeUnit^2)).plus <|
  (p.b.byInt (j.g*rangeUnit^2)).plus <|
  (p.ab.byInt (i.k*j.g*rangeUnit)).plus <|
  (p.bb.byInt (j.g*k.g*rangeUnit)).plus (p.abb.byInt (i.k*j.g*k.g))

theorem Card.read_fill (p : Card) (i j k : Point) :
    (p.fill i j k).read c d e f =
      3000000^3*p.value i.anis j.ratio k.ratio c d e f := by
  simp only [fill,Row.read_plus,Row.read_int,rangeUnit,value,Point.anis,Point.ratio]
  push_cast
  ring

theorem Weights.affine {u : I → ℝ} (h : Weights u) (v : I → ℝ) (a b : ℝ) :
    avg u (fun i => a+v i*b) = a + avg u v*b := by
  rw [avg_add u (fun _ => a) (fun i => v i*b),h.const]
  simp only [avg,Finset.sum_mul,mul_assoc]

theorem Weights.replace {u : I → ℝ} (h : Weights u) (v : I → ℝ) (F : ℝ → ℝ)
    (a b : ℝ) (he : ∀ x, F x = a+x*b) : avg u (fun i => F (v i)) = F (avg u v) := by
  simp only [he,h.affine]

theorem Card.mix {u : I → ℝ} (h : Weights u) (p : Card) (v s : I → ℝ) :
    third u (fun i j k => p.value (v i) (s j) (s k) c d e f) =
      p.value (avg u v) (avg u s) (avg u s) c d e f := by
  have h1 (i j) := h.replace s (fun x => p.value (v i) (s j) x c d e f)
    (p.value (v i) (s j) 0 c d e f)
    (s j*p.bb.read c d e f + v i*s j*p.abb.read c d e f)
    (by intro x; unfold value; ring)
  have h2 (i) := h.replace s (fun x => p.value (v i) x (avg u s) c d e f)
    (p.value (v i) 0 (avg u s) c d e f)
    (p.b.read c d e f+v i*p.ab.read c d e f+
     avg u s*p.bb.read c d e f+v i*avg u s*p.abb.read c d e f)
    (by intro x; unfold value; ring)
  simp only [third,second,h1,h2]
  exact h.replace v (fun x => p.value x (avg u s) (avg u s) c d e f)
    (p.value 0 (avg u s) (avg u s) c d e f)
    (p.a.read c d e f + avg u s*p.ab.read c d e f +
      avg u s*avg u s*p.abb.read c d e f)
    (by intro x; unfold value; ring)

end Blend
end FrustratedXXZ
