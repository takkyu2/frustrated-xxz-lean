module

public import J1J2.SeamProduct
public import J1J2.SeamShuffle

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

namespace Seam

open XY Matrix Finset SquareBand
open scoped MatrixOrder

open XY.Square XY.Square.Neel

open Trial.Double

open Letter


def along : Arrow Bool := ⟨false,true,by decide⟩
def back : Arrow Bool := ⟨true,false,by decide⟩
def stitch (r : Rotor) := (back.gate r) * (along.gate r)

theorem stitch_unit (r : Rotor) : IsGate (stitch r) := (back.unit r).mul (along.unit r)

def path := [back.map (small 0),along.map (small 0),back.map (small 1),along.map (small 1)]

theorem stitch_eq (r : Rotor) : coat (stitch r) = pulseTrain r path := by
  simp only [coat,stitch,extend_mul,Arrow.lift,path,pulseTrain,Matrix.mul_one,Matrix.mul_assoc]

abbrev Input := Signal Panel → ℤ
def finish (F : Input) (w : Signal Patch) :=
  let v := rename includePatch w
  F (keep false v) * F (keep true v)

def feed (p : Ratio) (F : Input) (i j : Patch) (b : Letter) :=
  emit p (finish F) path [(i,b),(j,b)]

def Observed (m : Table Panel) (F : Input) (D : ℕ) : Prop :=
  ∀ w, (D:ℂ) * moment m (transmit w) = F w

variable {m : Table Panel} {F : Input} {D : ℕ} {r : Rotor} {p : Ratio}

theorem finish_eq (hm : Rep m) (h : Observed m F D) (w : Signal Patch) :
    (D:ℂ)^2 * moment (pull includePatch (productState m m)) (transmit w) =
      finish F w := by
  rw [pull_moment (tensor_rep hm hm),lift_signal,split_moment hm hm]
  simp only [finish,Int.cast_mul,← h _]
  ring

def common (p : Ratio) (D : ℕ) := p.d^4*D^2

theorem feed_eq (hm : Rep m) (h : Observed m F D) (hp : p.Valid r)
    (i j : Patch) (b : Letter) :
    (common p D:ℝ)*(moment (joined m (stitch r)) (pulse i b * pulse j b)).re =
      (feed p F i j b:ℝ) := by
  have he := emit_eq hp (finish_eq hm h) path [(i,b),(j,b)]
  simp only [transmit,Matrix.mul_one] at he
  rw [joined,basisChange_moment,stitch_eq,← Complex.re_ofReal_mul]
  rw [common]
  push_cast
  rw [show (4:ℕ) = path.length from rfl,he,Complex.intCast_re]
  rfl

structure Terms where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  deriving DecidableEq

def Terms.add (u v : Terms) :=
  Terms.mk (u.a+v.a) (u.b+v.b) (u.c+v.c) (u.d+v.d)

def Terms.atPoint (u : Terms) (K g : ℝ) :=
  u.a+K*u.b-g*(u.c+K*u.d)

theorem Terms.point_add (u v : Terms) (K g : ℝ) :
    (u.add v).atPoint K g = u.atPoint K g + v.atPoint K g := by
  simp only [Terms.add,Terms.atPoint,Int.cast_add]
  ring

def weigh (p : Ratio) (F : Input) (i : Row) : Terms :=
  let f := fun a b => feed p F (face i a) (face i b)
  let u := f (0,0) (1,0)
  let v := f (0,0) (0,1)
  let w := f (0,0) (1,1)
  let k := f (0,1) (1,0)
  ⟨u z-u y + (v z-v y), -(u x+v x),w z-w y + (k z-k y),w x+k x⟩

def result (p : Ratio) (F : Input) :=
  ((weigh p F 0).add (weigh p F 1)).add ((weigh p F 2).add (weigh p F 3))

theorem weigh_eq (hm : Rep m) (h : Observed m F D) (hp : p.Valid r)
    (i : Row) (K g : ℝ) :
    (weigh p F i).atPoint K g = -(common p D:ℝ)*row (joined m (stitch r)) K g i := by
  simp only [weigh,Terms.atPoint,Int.cast_add,Int.cast_neg,Int.cast_sub,← feed_eq hm h hp,
    pulse,row,link]
  ring

theorem result_eq (hm : Rep m) (h : Observed m F D) (hp : p.Valid r) (K g : ℝ) :
    (result p F).atPoint K g =
      -(common p D:ℝ)*∑ i : Row, row (joined m (stitch r)) K g i := by
  simp only [result,Terms.point_add,weigh_eq hm h hp,Row,Fin.sum_univ_four]
  ring

end Seam

end FrustratedXXZ
