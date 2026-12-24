module

public import XXZ.FilterOp

/-!
# Integration by parts for the extensive commutator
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

theorem br_add (A B G : BulkOp) : bracket (A+B) G = bracket A G + bracket B G := by
  unfold bracket; noncomm_ring

theorem br_sub (A B G : BulkOp) : bracket (A-B) G = bracket A G - bracket B G := by
  unfold bracket; noncomm_ring

theorem br_scale {𝕜 : Type} [CommSemiring 𝕜] [Algebra 𝕜 ℂ] (s : 𝕜) (A B : BulkOp) :
    bracket (s • A) B = s • bracket A B := by
  simp [bracket,smul_sub]

theorem br_scale' {𝕜 : Type} [CommSemiring 𝕜] [Algebra 𝕜 ℂ] (s : 𝕜) (A B : BulkOp) :
    bracket A (s • B) = s • bracket A B := by
  simp [bracket,smul_sub]

theorem comm_scale (s : ℂ) (G A : BulkOp) :
    comm G (s • A) = s • comm G A := br_scale' _ _ _

theorem LocalSum.commute (hg : LocalSum G) (ha : LocalSum A) : LocalSum (comm G A) :=
  hg.br ha

namespace Passive

theorem move (h : Passive G w) (ha : LocalSum A) (hb : LocalSum B) :
    w (bracket (comm G A) B) = -w (bracket A (comm G B)) := by
  have hh := h.fixed _ (ha.br hb)
  rw [show comm G (bracket A B) = bracket (comm G A) B + bracket A (comm G B) by
    simp only [comm_apply,bracket]; noncomm_ring,map_add] at hh
  exact eq_neg_of_add_eq_zero_left hh

theorem exchange (h : Passive G w) (ha : LocalSum A) (hb : LocalSum B) :
    w (bracket (comm G A) B) = w (bracket (comm G B) A) := by
  rw [h.move ha hb,swap A,map_neg,neg_neg]

theorem shift (h : Passive G w) (ha : LocalSum A) (hb : LocalSum B) (p : P) :
    w (bracket (applyP G p A) B) = w (bracket A (applyP G p B)) := by
  induction p using poly_ind generalizing B with
  | hc a => rw [applyP_C,applyP_C,br_scale,br_scale']
  | ha p q ih ik =>
    rw [applyP_add,applyP_add,br_add,map_add,ih hb,ik hb,
      show bracket A (applyP G p B + applyP G q B) = _ from
        map_add (comm A) (applyP G p B) (applyP G q B),map_add]
    rfl
  | hx p ih =>
    rw [applyP_mul,applyP_X,h.move (h.source.commute (h.source.poly ha p)) hb,
      h.move (h.source.poly ha p) (h.source.commute hb),neg_neg,
      ih (h.source.commute (h.source.commute hb))]
    simp only [applyP_mul,applyP_X,applyP_comm]

theorem semidefinite (h : Passive G w) (ha : LocalSum A) :
    0 ≤ w (bracket (comm G A) (star A)) := by
  have hh := h.cost _ (ha.sub ha.adj) (by rw [star_sub,star_star,neg_sub])
  have hk := h.cost _ ((ha.add ha.adj).scale Complex.I) (by
    rw [star_smul,star_add,star_star,Complex.star_def,Complex.conj_I,neg_smul,add_comm])
  rw [comm_scale,br_scale,br_scale',smul_smul,Complex.I_mul_I,neg_one_smul,map_neg] at hk
  have he : bracket (comm G (A + star A)) (A + star A) -
      bracket (comm G (A - star A)) (A - star A) =
      bracket (comm G A) (star A) + bracket (comm G A) (star A) +
      (bracket (comm G (star A)) A + bracket (comm G (star A)) A) := by
    simp only [comm_apply,bracket]
    noncomm_ring
  have ht := congrArg w he
  rw [map_sub w,map_add w,map_add w,map_add w,h.exchange ha.adj ha] at ht
  linarith

end Passive

end XY.Square.Pulse
