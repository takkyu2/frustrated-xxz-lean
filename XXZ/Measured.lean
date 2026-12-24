module

public import XXZ.Leibniz

/-!
# Positive Stieltjes functionals from the intensive double commutator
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

def lines (G : BulkOp) (w : Observer) (A : BulkOp) : Form where
  toFun p := w (bracket (comm G (applyP G p A)) (star A)) / 2
  map_add' := by
    intro p q
    rw [applyP_add,map_add,br_add,map_add,add_div]
  map_smul' := by
    intro r p
    rw [smul_eq_C_mul,applyP_mul,applyP_C,map_smul,br_scale,map_smul]
    simp [mul_div_assoc]

theorem lines_eq (G : BulkOp) (w : Observer) (A : BulkOp) (p : P) :
    lines G w A p = w (bracket (comm G (applyP G p A)) (star A)) / 2 := rfl

theorem lines_X (G : BulkOp) (w : Observer) (A : BulkOp) (k : ℕ) :
    lines G w A (X^k) = w (bracket (((comm G)^(2*k+1)) A) (star A)) / 2 := by
  rw [lines_eq,applyP_power,pow_succ',mul_apply_eq_comp]

namespace Passive

theorem form_pair (h : Passive G w) (ha : LocalSum A) (p q : P) :
    lines G w A (p*q) =
      w (bracket (comm G (applyP G p A)) (star (applyP G q A))) / 2 := by
  have he := h.shift (h.source.commute (h.source.poly ha p)) ha.adj q
  rw [lines_eq,mul_comm p q,applyP_mul,← applyP_comm,he,applyP_star h.self]

theorem form_filter (h : Passive G w) (ha : LocalSum A) (p q : P) :
    lines G w (applyP G p A) q = lines G w A (q*p^2) := by
  rw [sq,← mul_assoc,h.form_pair ha,applyP_mul,lines_eq]

theorem form_der (h : Passive G w) (ha : LocalSum A) (p : P) :
    lines G w (comm G A) p = lines G w A (X*p) := by
  have hh := h.move (h.source.commute (h.source.commute (h.source.poly ha p))) ha.adj
  rw [lines_eq,lines_eq,comm_star h.self,applyP_mul,applyP_X,applyP_comm,hh]
  rw [show bracket _ (-comm G (star A)) = _ from
    map_neg (comm (comm G (comm G (applyP G p A)))) _,map_neg]
  rfl

theorem positive (h : Passive G w) (ha : LocalSum A) : Positive (lines G w A) := by
  have hk (B : BulkOp) (hb : LocalSum B) : 0 ≤ lines G w B 1 := by
    rw [lines_eq,applyP_one]
    exact div_nonneg (h.semidefinite hb) (by norm_num)
  refine ⟨fun p => ?_,fun p => ?_⟩
  · have hh := hk _ (h.source.poly ha p)
    rwa [h.form_filter ha,one_mul] at hh
  have hh := hk _ (h.source.commute (h.source.poly ha p))
  rwa [h.form_der (h.source.poly ha p),mul_one,h.form_filter ha] at hh

end Passive

end XY.Square.Pulse
