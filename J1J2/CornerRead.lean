module

public import J1J2.CornerTest

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.RotorBox Matrix Finset


namespace Trial

variable {ι X : Type} [Fintype ι] [Fintype X] [DecidableEq ι] [DecidableEq X]
  {C : Circuit ι X} {g : Bipart ι X} {a b c d : ι} {z w p q : X} {A B M : Op X} {S : Finset ι}

omit [Fintype ι] [DecidableEq ι] [DecidableEq X] in
theorem paired_left (k : Corner g p q) : Paired g g.circuit (skewY p * skewY q) p q := by
  constructor
  · intro a b ha hb hd
    change skewY (g.src a)*pauliX (g.dst a)*(skewY (g.src b)*pauliX (g.dst b)) = _
    rw [← mul_assoc,mul_assoc (skewY _),(x_y (g.apart b a).symm).eq,← mul_assoc,
      mul_assoc,hd,x_square,mul_one,ha,hb]
  intro i
  have hp : g.dst i ≠ p := by rw [← k.sa]; exact (g.apart _ _).symm
  have hq : g.dst i ≠ q := by rw [← k.sb]; exact (g.apart _ _).symm
  exact (z_y hp).mul_right (z_y hq)

omit [Fintype ι] [DecidableEq ι] [DecidableEq X] in
theorem paired_right (k : Corner (reverse g) p q) :
    Paired (reverse g) g.circuit (-(pauliX p * pauliX q)) p q := by
  constructor
  · intro a b ha hb hd
    change g.dst a = p at ha
    change g.dst b = q at hb
    change g.src a = g.src b at hd
    change skewY (g.src a)*pauliX (g.dst a)*(skewY (g.src b)*pauliX (g.dst b)) = _
    rw [← mul_assoc,mul_assoc (skewY _),(x_y (g.apart b a).symm).eq,← mul_assoc,
      mul_assoc,hd,y_square,neg_one_mul,ha,hb]
  intro i
  have hp : g.src i ≠ p := by rw [← k.sa]; exact g.apart _ _
  have hq : g.src i ≠ q := by rw [← k.sb]; exact g.apart _ _
  exact ((z_x hp).mul_right (z_x hq)).neg_right

omit [DecidableEq X] in
theorem vac_xx (h : p ≠ q) : ev (emptyWave X) (pauliX p * pauliX q) = 0 :=
  ((anti_zx _).mul_right (z_x h)).zero (z_adj _) (empty_z _)

omit [DecidableEq X] in
theorem vac_yy (h : p ≠ q) : ev (emptyWave X) (skewY p * skewY q) = 0 :=
  ((anti_zy _).mul_right (z_y h)).zero (z_adj _) (empty_z _)

omit [DecidableEq X] in
theorem vac_zz (A : Op X) (p q : X) :
    ev (emptyWave X) (A * (pauliZ p * pauliZ q)) = ev (emptyWave X) A := by
  rw [← br_ev,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,empty_z,empty_z,br_ev]

theorem left_read (k : Corner g p q) (hg : g.Regular) (r : Rotor) :
    Read (g.circuit.state r univ) p q (sharedSin r) 0 (sharedCos r) := by
  have h := paired_left k
  have hc := left_leaf g
  have hm : skewY p * skewY q * (pauliX p * pauliX q) = pauliZ p * pauliZ q := by
    rw [← mul_assoc,mul_assoc (skewY p),(x_y k.ne).symm.eq,
      ← mul_assoc,yx,mul_assoc,yx]
  refine ⟨?_,?_,?_⟩
  · rw [evaluate k r hc hg h (local_product k (left_x g)),hm,empty_ev_zz,vac_xx k.ne,
      mul_zero,zero_add,mul_one]
  · have he (i) : Commute (skewY p * skewY q) (g.circuit.P i) := by
      have hp : g.dst i ≠ p := by rw [← k.sa]; exact (g.apart _ _).symm
      have hq : g.dst i ≠ q := by rw [← k.sb]; exact (g.apart _ _).symm
      exact ((y_y ..).mul_right (x_y hp).symm).mul_left ((y_y ..).mul_right (x_y hq).symm)
    rw [Circuit.state,ev_gate,(g.circuit.run_unit r _).fixed
      (g.circuit.run_commute r _ (fun i _ => he i)),vac_yy k.ne,Complex.ofReal_zero]
  · rw [evaluate k r hc hg h (local_product k (left_z g)),vac_zz,empty_ev_zz,vac_yy k.ne,
      mul_one,mul_zero,add_zero]

theorem right_read (k : Corner (reverse g) p q) (hg : g.Regular) (r : Rotor) :
    Read (g.circuit.state r univ) p q 0 (-sharedSin r) (sharedCos r) := by
  have h := paired_right k
  have hc := right_leaf g
  have hm : -(pauliX p * pauliX q) * (skewY p * skewY q) = -(pauliZ p * pauliZ q) := by
    rw [neg_mul,← mul_assoc,mul_assoc (pauliX p),(x_y k.ne.symm).eq,
      ← mul_assoc,xy,mul_assoc,xy,neg_mul,mul_neg,neg_neg]
  refine ⟨?_,?_,?_⟩
  · have he (i) : Commute (pauliX p * pauliX q) (g.circuit.P i) := by
      have hp : p ≠ g.src i := by rw [← k.sa]; exact (g.apart _ _).symm
      have hq : q ≠ g.src i := by rw [← k.sb]; exact (g.apart _ _).symm
      exact ((x_y hp).mul_right (x_x ..)).mul_left ((x_y hq).mul_right (x_x ..))
    rw [Circuit.state,ev_gate,(g.circuit.run_unit r _).fixed
      (g.circuit.run_commute r _ (fun i _ => he i)),vac_xx k.ne,Complex.ofReal_zero]
  · rw [evaluate k r hc (reversed hg) h (local_product k (right_y g)),hm,ev_neg,empty_ev_zz,
      vac_yy k.ne,mul_zero,zero_add,mul_neg,mul_one,Complex.ofReal_neg]
  · rw [evaluate k r hc (reversed hg) h (local_product k (right_z g)),vac_zz,ev_neg,
      empty_ev_zz,vac_xx k.ne,mul_one,neg_zero,mul_zero,add_zero]

end Trial
end FrustratedXXZ
