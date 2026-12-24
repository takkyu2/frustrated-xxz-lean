module

public import J1J2.BlendMean

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Blend

variable {I : Type} [Fintype I] {K g c d e f : ℝ} {ω : State}


structure Row where
  a : ℤ
  x : ℤ
  z : ℤ
  y : ℤ
  v : ℤ
deriving DecidableEq

namespace Row

def read (p : Row) (c d e f : ℝ) :=
  (p.a:ℝ)+p.x*c+p.z*d+p.y*e+p.v*f

def plus (p q : Row) : Row :=
  ⟨p.a+q.a,p.x+q.x,p.z+q.z,p.y+q.y,p.v+q.v⟩

def byInt (p : Row) (m : ℤ) : Row := ⟨p.a*m,p.x*m,p.z*m,p.y*m,p.v*m⟩

def ok (p : Row) := |p.x|+|p.z|+|p.y|+|p.v| ≤ 4*p.a

instance (p : Row) : Decidable p.ok := by unfold ok; infer_instance

theorem read_plus (p q : Row) :
    (p.plus q).read c d e f = p.read c d e f + q.read c d e f := by
  simp only [read,plus,Int.cast_add]
  ring

theorem read_int (p : Row) (m : ℤ) :
    (p.byInt m).read c d e f = (m:ℝ)*p.read c d e f := by
  simp only [read,byInt,Int.cast_mul]
  ring

theorem term {t : ℤ} (hc : |c| ≤ 1/4) : -|(t:ℝ)|/4 ≤ t*c := by
  have hu := (neg_le_abs _).trans ((abs_mul (t:ℝ) c).le.trans
    (mul_le_mul_of_nonneg_left hc (abs_nonneg _)))
  linarith only [hu]

theorem nonneg {p : Row} (h : p.ok)
    (hc : |c| ≤ 1/4) (hd : |d| ≤ 1/4) (he : |e| ≤ 1/4) (hf : |f| ≤ 1/4) :
    0 ≤ p.read c d e f := by
  have hx : |(p.x:ℝ)|+|(p.z:ℝ)|+|(p.y:ℝ)|+|(p.v:ℝ)| ≤ 4*(p.a:ℝ) := by
    unfold ok at h
    exact_mod_cast h
  unfold read
  linarith only [hx,term (t:=p.x) hc,term (t:=p.z) hd,term (t:=p.y) he,term (t:=p.v) hf]

end Row

def pairSum (F : I → I → Row) (i j : I) := (F i j).plus (F j i)

def tripleSum (F : I → I → I → Row) (i j k : I) :=
  (pairSum (F i) j k).plus <| (pairSum (F k) i j).plus (pairSum (F j) k i)

def orbitSum (F : I → I → I → I → Row) (i j k l : I) :=
  (tripleSum (F i) j k l).plus <| (tripleSum (F l) i j k).plus <|
    (tripleSum (F k) l i j).plus (tripleSum (F j) k l i)

theorem second_add (u : I → ℝ) (G H : I → I → ℝ) :
    second u (fun i j => G i j + H i j) = second u G + second u H := by
  simp only [second,avg_add]

theorem third_add (u : I → ℝ) (G H : I → I → I → ℝ) :
    third u (fun i j k => G i j k + H i j k) = third u G + third u H := by
  simp only [third,second_add,avg_add]

theorem fourth_add (u : I → ℝ) (G H : I → I → I → I → ℝ) :
    fourth u (fun i j k l => G i j k l + H i j k l) = fourth u G + fourth u H := by
  simp only [fourth,third_add,avg_add]

theorem second_pair (u : I → ℝ) (F : I → I → Row) :
    second u (fun i j => (pairSum F i j).read c d e f) =
      2 * second u (fun i j => (F i j).read c d e f) := by
  simp only [pairSum,Row.read_plus,avg_add,second]
  rw [← avg_swap u (fun i j => (F i j).read c d e f)]
  ring

end Blend
end FrustratedXXZ
