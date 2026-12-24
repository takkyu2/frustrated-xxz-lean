module

public import XXZ.Circuit

/-!
# Symmetric second variation of mixed symmetric and skew drives
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator


theorem sym_add (A B : BulkOp) : sym (A+B) = sym A + sym B := by
  simp only [sym,star_add,smul_add]
  abel

theorem sym_real (c : ℝ) (A : BulkOp) : sym (c • A) = c • sym A := by
  simp only [sym,star_smul,star_trivial,smul_add,smul_comm (1/2:ℝ) c]

theorem sym_self {A : BulkOp} (h : star A = A) : sym A = A := by
  rw [sym,h,← two_smul ℝ,smul_smul]
  norm_num

theorem sym_zero {A : BulkOp} (h : star A = -A) : sym A = 0 := by simp [sym,h]

theorem br_sum (A B G : BulkOp) : bracket A (B+G) = bracket A B + bracket A G := by
  unfold bracket; noncomm_ring

theorem star_plus {A B : BulkOp} (ha : star A = A) (hb : star B = B) :
    star (bracket A B) = -bracket A B := by rw [bracket_star,ha,hb,swap]

theorem star_minus {A B : BulkOp} (ha : star A = -A) (hb : star B = -B) :
    star (bracket A B) = -bracket A B := by
  rw [bracket_star,ha,hb]; unfold bracket; noncomm_ring

theorem star_left {A B : BulkOp} (ha : star A = -A) (hb : star B = B) :
    star (bracket A B) = bracket A B := by
  rw [bracket_star,ha,hb]; unfold bracket; noncomm_ring

theorem star_right {A B : BulkOp} (ha : star A = A) (hb : star B = -B) :
    star (bracket A B) = bracket A B := by
  rw [bracket_star,ha,hb]; unfold bracket; noncomm_ring

theorem rectify {G X Y R M N U' V V' : BulkOp}
    (hg : star G = G) (hx : star X = X) (hy : star Y = -Y) (hr : star R = -R)
    (hm : star M = -M) (hn : star N = N) (hv : star V = V) (hd : star V' = V')
    (hr' : residual G (X+Y) (M+N) U' = R) (B : BulkOp) :
    sym (induced G (X+Y) B (M+N) U' V V') =
      sym B + V' + (1/2:ℝ) • (bracket M X + bracket N (Y+R)) := by
  have hh : induced G (X+Y) B (M+N) U' V V' =
      B + V' + bracket V G + (1/2:ℝ) • bracket (M+N) (X+(Y+R)) := by
    rw [← hr',residual,induced]
    simp only [br_sum]
    module
  have he : star (Y+R) = -(Y+R) := by rw [star_add,hy,hr,neg_add]
  rw [hh,br_add M N,br_sum M,br_sum N]
  simp only [sym_add,sym_real,sym_self hd,sym_zero (star_plus hv hg),
    sym_self (star_left hm hx),sym_zero (star_minus hm he),sym_zero (star_plus hn hx),
    sym_self (star_right hn he),add_zero,zero_add]

end XY.Square.Pulse
