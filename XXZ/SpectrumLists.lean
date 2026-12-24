module

public import XXZ.SpectrumMatch

/-!
# Integer convolution and a checked interval sum of squares
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Momentum.Spectrum

open Finset Matrix Instrument Pulse.Axis

variable {L n j : ℕ} {t K r s a b A B C D J x y z d : ℝ}
  {m : ℤ} {ψ : Wave (Site L)} {q : Bool} {p : Site L} {ω : State}

abbrev Row := List ℤ

def evaluate (x : ℝ) : Row → ℝ
  | [] => 0
  | a::p => a + x * evaluate x p

def plus : Row → Row → Row
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b)::plus p q

def scale (a : ℤ) (p : Row) := p.map fun z => a*z

def times : Row → Row → Row
  | [], _ => []
  | a::p, q => plus (scale a q) (0::times p q)

def floorAt : Row → ℤ
  | [] => 0
  | a::p => a + min 0 (floorAt p)

variable {p v w u R : Row}

theorem eval_plus (x : ℝ) (p q : Row) :
    evaluate x (plus p q) = evaluate x p + evaluate x q := by
  induction p generalizing q with
  | nil => simp [plus,evaluate]
  | cons a p ih =>
    cases q with
    | nil => simp [plus,evaluate]
    | cons b q =>
      simp only [plus,evaluate,ih,Int.cast_add]
      ring

theorem eval_scale (x : ℝ) (a : ℤ) (p : Row) :
    evaluate x (scale a p) = a * evaluate x p := by
  unfold scale
  induction p with
  | nil => simp [evaluate]
  | cons b p ih =>
    simp only [List.map_cons,evaluate,ih,Int.cast_mul]
    ring

theorem eval_times (x : ℝ) (p q : Row) :
    evaluate x (times p q) = evaluate x p * evaluate x q := by
  induction p with
  | nil => simp [times,evaluate]
  | cons a p ih =>
    rw [times,eval_plus,eval_scale,evaluate,evaluate,ih,Int.cast_zero]
    ring

theorem floor_le (hx : 0 ≤ x) (hy : x ≤ 1) (p : Row) :
    (floorAt p:ℝ) ≤ evaluate x p := by
  induction p with
  | nil => simp [floorAt,evaluate]
  | cons a p ih =>
    rw [floorAt,evaluate,Int.cast_add,Int.cast_min,Int.cast_zero]
    gcongr
    exact le_trans (show min 0 (floorAt p:ℝ) ≤ x * (floorAt p:ℝ) from
      min_le_iff.mpr (by rcases le_total 0 (floorAt p:ℝ) with h|h
                         · left; exact mul_nonneg hx h
                         right; nlinarith)) (mul_le_mul_of_nonneg_left ih hx)

def cert (w p u v R : Row) : Prop :=
  w = plus (times p p)
    (plus (times u u) (plus (times [0,1,-1] (times v v)) R)) ∧ 0 ≤ floorAt R

instance (w p u v R : Row) : Decidable (cert w p u v R) := by unfold cert; infer_instance

theorem checked (h : cert w p u v R) (hx : 0 ≤ x) (hy : x ≤ 1) :
    evaluate x p ^ 2 ≤ evaluate x w := by
  have he : 0 ≤ evaluate x R := (show (0:ℝ) ≤ floorAt R by exact_mod_cast h.2).trans (floor_le hx hy R)
  rw [h.1]
  simp only [eval_plus,eval_times,evaluate,Int.cast_zero,Int.cast_one,Int.cast_neg]
  linarith only [he,sq_nonneg (evaluate x u),
    mul_nonneg (mul_nonneg hx (sub_nonneg.mpr hy)) (sq_nonneg (evaluate x v))]

end XY.Square.Momentum.Spectrum
