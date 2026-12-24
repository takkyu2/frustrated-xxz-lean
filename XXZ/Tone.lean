module

public import XXZ.Beats

/-!
# A harmonic with a purely skew first-order residual
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator


structure Tone where
  v : ℝ
  X : BulkOp
  Y : BulkOp
  M : BulkOp
  N : BulkOp
  R : BulkOp

namespace Tone

structure Valid (G : BulkOp) (p : Tone) : Prop where
  pos : 0 < p.v
  lc : LocalSum p.X
  ls : LocalSum p.Y
  lm : LocalSum p.M
  ln : LocalSum p.N
  lr : LocalSum p.R
  hx : star p.X = p.X
  hy : star p.Y = -p.Y
  hm : star p.M = -p.M
  hn : star p.N = p.N
  hr : star p.R = -p.R
  cosine : p.X + p.v • p.N - comm G p.M = 0
  sine : p.Y - p.v • p.M - comm G p.N = p.R

def drive (p : Tone) (z : ℂ) := co p.v z • p.X + si p.v z • p.Y
def main (p : Tone) (z : ℂ) := co p.v z • p.M + si p.v z • p.N
def main' (p : Tone) (z : ℂ) := (-si p.v z * p.v) • p.M + (co p.v z * p.v) • p.N
def mix (p q : Tone) (z : ℂ) :=
  firstMix p.v q.v z • bracket p.M q.X + lastMix p.v q.v z • bracket p.N (q.Y+q.R)
def mix' (p q : Tone) (z : ℂ) :=
  firstMix' p.v q.v z • bracket p.M q.X + lastMix' p.v q.v z • bracket p.N (q.Y+q.R)
def weight (p q : Tone) := bracket p.M q.X + bracket p.N (q.Y+q.R)
def boost (p : Tone) := (1/4:ℝ) • weight p p
def tail (p : Tone) (t : ℝ) := Real.sin (p.v*t) • p.R

variable {G : BulkOp} {p q : Tone} {P : ℝ}

theorem Valid.wave (h : Valid G p) :
    Mode p.drive (fun z => (-si p.v z * p.v) • p.X + (co p.v z * p.v) • p.Y) :=
  (Mode.single h.lc (co_der p.v)).add (Mode.single h.ls (si_der p.v))

theorem Valid.top (h : Valid G p) : Mode p.main p.main' :=
  (Mode.single h.lm (co_der p.v)).add (Mode.single h.ln (si_der p.v))

theorem Valid.pair (h : Valid G p) (k : Valid G q) : Mode (mix p q) (mix' p q) :=
  (Mode.single (h.lm.br k.lc) (first_der p.v q.v)).add
    (Mode.single (h.ln.br (k.ls.add k.lr)) (last_der p.v q.v))

theorem drive_eq (p : Tone) (t : ℝ) : p.drive t =
    Real.cos (p.v*t) • p.X + Real.sin (p.v*t) • p.Y := by
  rw [drive,co_real,si_real,Complex.coe_smul,Complex.coe_smul]

theorem main_eq (p : Tone) (t : ℝ) : p.main t =
    Real.cos (p.v*t) • p.M + Real.sin (p.v*t) • p.N := by
  rw [main,co_real,si_real,Complex.coe_smul,Complex.coe_smul]

theorem der_eq (p : Tone) (t : ℝ) : p.main' t =
    (-Real.sin (p.v*t)*p.v) • p.M + (Real.cos (p.v*t)*p.v) • p.N := by
  rw [main',co_real,si_real,← Complex.ofReal_neg,← Complex.ofReal_mul,← Complex.ofReal_mul,
    Complex.coe_smul,Complex.coe_smul]

theorem Valid.res (h : Valid G p) (t : ℝ) :
    residual G (p.drive t) (p.main t) (p.main' t) = p.tail t := by
  rw [residual,drive_eq,main_eq,der_eq,swap _ G,← comm_apply,map_add,map_smul,map_smul]
  have hc := sub_eq_zero.mp h.cosine
  have hs : comm G p.N = p.Y - p.v • p.M - p.R := by rw [← h.sine]; abel
  rw [← hc,hs,tail]
  module

theorem Valid.reflect (h : Valid G p) (he : EvenTone P p.v) (t : ℝ) :
    star (p.drive t) = p.drive ((P-t:ℝ):ℂ) := by
  rw [drive_eq,drive_eq,star_add,star_smul,star_smul,h.hx,h.hy,
    mul_sub,Real.cos_sub,Real.sin_sub,he.1,he.2]
  simp

theorem Valid.initial (h : Valid G p) (he : EvenTone P p.v) :
    star (p.main P) = -p.main P := by simp [main_eq,he.1,he.2,h.hm]

theorem vanish (hp : EvenTone P p.v) (hq : EvenTone P q.v) : p.mix q P = 0 := by
  simp [mix,(mix_zero hp hq).1,(mix_zero hp hq).2]

end Tone

end XY.Square.Pulse
