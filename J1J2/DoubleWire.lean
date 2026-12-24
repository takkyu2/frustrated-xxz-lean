module

public import J1J2.DoubleStamp

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ.Trial.Double

open XY XY.Square XY.Square.RotorBox Matrix Finset

variable {n : ℕ} {ι X : Type} [Fintype X] {e : Fin n ↪ X}
  {A B C : Op X} {u v : Bool}

abbrev Wire (n : ℕ) := Fin n × Fin n

def generator (e : Fin n ↪ X) (a : Wire n) : Op X :=
  skewY (e a.1) * pauliX (e a.2)

def Code.fire (w : Code) (a : Wire n) : Code := (w.pushY a.1).pushX a.2

def Code.changes (w : Code) (a : Wire n) :=
  (w.x.testBit a.1.val ^^ w.z.testBit a.1.val) ^^ w.z.testBit a.2.val

variable {w : Code}

theorem Stamp.fire (h : Stamp e A w) (a : Wire n) :
    Stamp e (A * generator e a) (w.fire a) := by
  rw [generator, ← mul_assoc]
  exact (h.pushY a.1).pushX a.2

theorem Stamp.grade (h : Stamp e A w) (a : Wire n) :
    Grade A (generator e a) (w.changes a) := by
  have hx (i : Fin n) := h.left (e i)
  have hz (i : Fin n) := h.right (e i)
  simp only [hit] at hx hz
  rw [generator,y_form]
  exact ((hz _).both (hx _)).both (hx _)

structure Ratio where
  c : ℤ
  s : ℤ
  d : ℕ

structure Ratio.Valid (p : Ratio) (r : Rotor) : Prop where
  pos : 0 < p.d
  cos : (p.d:ℝ)*r.cos = p.c
  sin : (p.d:ℝ)*r.sin = p.s

def raw (p : Ratio) (finish : Code → ℤ) : List (Wire n) → Code → ℤ
  | [], w => finish w
  | a::t, w =>
    if w.changes a then p.c * raw p finish t w + p.s * raw p finish t (w.fire a)
    else (p.d:ℤ) * raw p finish t w

def region : List (Wire n) → ℕ
  | [] => 0
  | a::t => pin a.1 ||| pin a.2 ||| region t

def blocked (l : List (Wire n)) (w : Code) : Bool := (w.x &&& region l) != w.x

theorem absent {p : Ratio} {l : List (Wire n)} {j : ℕ}
    (hx : w.x.testBit j = true) (hv : (region l).testBit j = false) :
    raw p Code.value l w = 0 := by
  induction l generalizing w with
  | nil =>
    have he : w.x ≠ 0 := by intro ha; simp [ha] at hx
    simp [raw,Code.value,he]
  | cons a l ih =>
    simp only [region,Nat.testBit_or,Bool.or_eq_false_iff] at hv
    have h : (w.fire a).x.testBit j = true := by
      simp [Code.fire,Code.pushX,Code.pushY,Code.pushZ,Nat.testBit_xor,hx,hv.1.1,hv.1.2]
    simp [raw,ih hx hv.2,ih h hv.2]

theorem stopped {p : Ratio} {l : List (Wire n)} (h : blocked l w) :
    raw p Code.value l w = 0 := by
  by_contra hu
  have he : w.x &&& region l = w.x := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_and]
    cases hx : w.x.testBit j <;> cases hv : (region l).testBit j <;> try rfl
    exact (hu (absent hx hv)).elim
  simp [blocked,he] at h

def prune (p : Ratio) : List (Wire n) → Code → ℤ
  | [], w => w.value
  | a::t, w =>
    if blocked (a::t) w then 0 else
    if w.changes a then p.c * prune p t w + p.s * prune p t (w.fire a)
    else (p.d:ℤ) * prune p t w

theorem prune_eq (p : Ratio) (l : List (Wire n)) :
    prune p l = raw p Code.value l := by
  induction l with
  | nil => funext w; rfl
  | cons a t ih =>
    funext w
    by_cases h : blocked (a::t) w
    · rw [stopped h,prune,ite_eq_left h]
    rw [prune,ite_eq_right h,ih,raw]

end FrustratedXXZ.Trial.Double
