module

public import XXZ.Passive

/-!
# Even polynomials in the Hamiltonian commutator
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

open Polynomial Spectral

variable {A B G T : BulkOp} {w : Observer} {p q : P} {a b c : ℝ} {d e : ℕ}

def applyP (G : BulkOp) (p : P) (A : BulkOp) := aeval ((comm G)^2) p A

theorem applyP_add (G : BulkOp) (p q : P) (A : BulkOp) :
    applyP G (p+q) A = applyP G p A + applyP G q A := by
  rw [applyP,map_add]; rfl

theorem applyP_sub (G : BulkOp) (p q : P) (A : BulkOp) :
    applyP G (p-q) A = applyP G p A - applyP G q A := by
  rw [applyP,map_sub]; rfl

theorem applyP_mul (G : BulkOp) (p q : P) (A : BulkOp) :
    applyP G (p*q) A = applyP G p (applyP G q A) := by
  rw [applyP,map_mul,mul_apply_eq_comp]; rfl

theorem applyP_one (G A : BulkOp) : applyP G 1 A = A := by rw [applyP,map_one]; rfl

theorem applyP_C (G : BulkOp) (a : ℝ) (A : BulkOp) :
    applyP G (C a) A = a • A := by
  rw [applyP,aeval_C,Algebra.algebraMap_eq_smul_one]; rfl

theorem applyP_X (G A : BulkOp) : applyP G X A = comm G (comm G A) := by
  rw [applyP,aeval_X,sq,mul_apply_eq_comp]

theorem applyP_power (G A : BulkOp) (k : ℕ) :
    applyP G (X^k) A = ((comm G)^(2*k)) A := by rw [applyP,aeval_X_pow,pow_mul]

theorem poly_ind {H : P → Prop} (p : P) (hc : ∀ a : ℝ, H (C a))
    (ha : ∀ p q, H p → H q → H (p+q)) (hx : ∀ p, H p → H (X*p)) : H p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => exact ha p q hp hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    induction n with
    | zero => simpa using hc a
    | succ n ih => rw [pow_succ',mul_left_comm]; exact hx _ ih

theorem LocalSum.poly (h : LocalSum G) (k : LocalSum A) (p : P) :
    LocalSum (applyP G p A) := by
  induction p using poly_ind with
  | hc a => rw [applyP_C]; exact k.real _
  | ha p q ih ik => rw [applyP_add]; exact ih.add ik
  | hx p ih => rw [applyP_mul,applyP_X]; exact h.br (h.br ih)

theorem comm_star (hg : star G = G) (A : BulkOp) :
    star (comm G A) = -comm G (star A) := by
  rw [comm_apply,bracket_star,hg,swap]; rfl

theorem applyP_star (hg : star G = G) (p : P) (A : BulkOp) :
    star (applyP G p A) = applyP G p (star A) := by
  induction p using poly_ind with
  | hc a => rw [applyP_C,applyP_C,star_smul,star_trivial]
  | ha p q ih ik => rw [applyP_add,applyP_add,star_add,ih,ik]
  | hx p ih =>
    simp only [applyP_mul,applyP_X,comm_star hg,map_neg,neg_neg,ih]

theorem applyP_comm (G : BulkOp) (p : P) (A : BulkOp) :
    applyP G p (comm G A) = comm G (applyP G p A) := by
  induction p using poly_ind with
  | hc a => rw [applyP_C,applyP_C,map_smul]
  | ha p q ih ik => rw [applyP_add,applyP_add,ih,ik,map_add]
  | hx p ih => simp only [applyP_mul,applyP_X,ih]

end XY.Square.Pulse
