module

public import XXZ.Synthesis

/-!
# Controlling the real residual of a finite harmonic family
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [Fintype ι] {G : BulkOp} {T : ι → Tone} {P : ℝ}

variable {w : Observer} {A B : BulkOp} {ε : ℝ}

theorem fine_der (G A : BulkOp) : fine G A = -(1/2:ℝ) • bracket (comm G A) A := by
  rw [fine,comm_apply]
  congr 1
  unfold bracket; noncomm_ring

theorem fine_lines (G A : BulkOp) (h : star A = -A) (w : Observer) :
    w (fine G A) = lines G w A 1 := by
  rw [fine_der,lines_eq,applyP_one,h,show bracket (comm G A) (-A) =
    -bracket (comm G A) A from map_neg (comm (comm G A)) _,map_neg,map_smul,smul_eq_mul]
  ring

theorem Passive.fine_pos (h : Passive G w) (ha : LocalSum A) (he : star A = -A) :
    0 ≤ w (fine G A) := by
  rw [fine_der,map_smul,smul_eq_mul]
  exact mul_nonneg_of_nonpos_of_nonpos (by norm_num) (h.cost A ha he)

theorem Passive.fine_add (h : Passive G w) (ha : LocalSum A) (hb : LocalSum B)
    (hu : star A = -A) (hv : star B = -B) :
    w (fine G (A+B)) ≤ 2*(w (fine G A) + w (fine G B)) := by
  have hh := h.fine_pos (ha.sub hb) (by rw [star_sub,hu,hv,neg_sub_neg,neg_sub])
  have he : fine G (A+B) + fine G (A-B) = (2:ℝ) • (fine G A + fine G B) := by
    unfold fine
    rw [← smul_add,← smul_add,smul_comm (2:ℝ),two_smul]
    congr 1
    unfold bracket; noncomm_ring
  have ht := congrArg w he
  rw [map_add w,map_smul,smul_eq_mul,map_add w] at ht
  linarith

omit [Fintype ι] in
theorem Passive.fine_sum (h : Passive G w) {R : ι → BulkOp}
    (ha : ∀ i, LocalSum (R i)) (hs : ∀ i, star (R i) = -R i)
    (he : 0 ≤ ε) (hc : ∀ i, w (fine G (R i)) ≤ ε) (s : Finset ι) :
    w (fine G (∑ i ∈ s, R i)) ≤ 4^s.card * ε := by
  induction s using Finset.induction_on with
  | empty => simpa [fine,bracket]
  | @insert i s hi ih =>
    have hl := h.fine_add (ha i) (LocalSum.sum s fun j _ => ha j) (hs i)
      (by rw [star_sum,← sum_neg_distrib]; exact sum_congr rfl fun _ _ => hs _)
    rw [sum_insert hi,card_insert_of_notMem hi,pow_succ]
    have hm := le_mul_of_one_le_left he (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 4) (n := s.card))
    linarith only [hl,ih,hc i,hm]

theorem Chord.guard (h : Chord G T P) (hw : Passive G w) (he : 0 ≤ ε)
    (hc : ∀ i, w (fine G (T i).R) ≤ ε) (t : ℝ) :
    w (fine G (leftOver T t)) ≤ 4^Fintype.card ι * ε := by
  rw [← Finset.card_univ]
  refine hw.fine_sum (R := fun i => (T i).tail t)
    (fun i => (h.valid i).lr.real _) (fun i => ?_) he (fun i => ?_) _
  · rw [Tone.tail,star_smul,star_trivial,(h.valid i).hr,smul_neg]
  have hh (s : ℝ) : fine G (s • (T i).R) = s^2 • fine G (T i).R := by
    simp only [fine,br_scale,br_scale']
    module
  rw [Tone.tail,hh,map_smul,smul_eq_mul]
  exact (mul_le_of_le_one_left (hw.fine_pos (h.valid i).lr (h.valid i).hr)
    (Real.sin_sq_le_one _)).trans (hc i)

end XY.Square.Pulse
