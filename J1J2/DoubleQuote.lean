module

public import J1J2.DoubleCone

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

def cost (p q : Ratio) (l k : List (Wire n)) (w : Code) :=
  raw p (prune q k) l w

def weight (p q : Ratio) (l k : List (Wire n)) : ℕ :=
  p.d^l.length * q.d^k.length

def price (p q : Ratio) (l k : List (Wire n)) (w : Code) : ℝ :=
  (cost p q l k w:ℝ) / weight p q l k

theorem Layout.price_eq (h : Layout e g f l k x y) (hp : p.Valid r) (hq : q.Valid s)
    {w : Code} (hs : Stamp e A w) (ha : LocalTest A (e x) (e y)) :
    ev (state g f r s) A = (price p q l k w:ℂ) := by
  have hb := scale_run hp (scale_run hq (start e) h.second h.back) h.first h.front hs
  have hd : 0 < weight p q l k := mul_pos (pow_pos hp.pos _) (pow_pos hq.pos _)
  rw [h.restrict r s ha,price,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_intCast,
    eq_div_iff (by exact_mod_cast hd.ne'),mul_comm,weight,cost,prune_eq]
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow]
  rw [mul_one] at hb
  exact hb

omit [Fintype ι] in
theorem supportsX (u v : X) : LocalTest (pauliX u * pauliX v) u v :=
  fun {_ _} h _ k _ => ((x_y h.symm).mul_right (x_x _ _)).mul_left
    ((x_y k.symm).mul_right (x_x _ _))

omit [Fintype ι] in
theorem supportsY (u v : X) : LocalTest (skewY u * skewY v) u v :=
  fun {_ _} _ h _ k => ((y_y _ _).mul_right (x_y h).symm).mul_left
    ((y_y _ _).mul_right (x_y k).symm)

omit [Fintype ι] in
theorem supportsZ (u v : X) : LocalTest (pauliZ u * pauliZ v) u v :=
  fun {_ _} h jh k jk => ((z_y h.symm).mul_right (z_x jh.symm)).mul_left
    ((z_y k.symm).mul_right (z_x jk.symm))

def xx (x y : Fin n) : Code := (blank.pushX x).pushX y
def yy (x y : Fin n) : Code := (blank.pushY x).pushY y
def zz (x y : Fin n) : Code := (blank.pushZ x).pushZ y

theorem Layout.read (h : Layout e g f l k x y) (hp : p.Valid r) (hq : q.Valid s) :
    Read (state g f r s) (e x) (e y) (price p q l k (xx x y))
      (price p q l k (yy x y)) (price p q l k (zz x y)) := by
  have ht := initial e
  refine ⟨h.price_eq hp hq ?_ (supportsX _ _),h.price_eq hp hq ?_ (supportsY _ _),
    h.price_eq hp hq ?_ (supportsZ _ _)⟩
  · simpa [xx] using (ht.pushX x).pushX y
  · simpa [yy] using (ht.pushY x).pushY y
  simpa [zz] using (ht.pushZ x).pushZ y

end FrustratedXXZ.Trial.Double
