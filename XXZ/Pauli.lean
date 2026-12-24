module

public import XXZ.LagTest

/-!
# Single-site real spin matrices and disjoint commutation
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Iso

variable {S : Type} [Fintype S] {i j k : S}

def sx (i : S) : Op S := ladder i false + ladder i true
def sy (i : S) : Op S := ladder i false - ladder i true
def sz (i : S) : Op S := hop i i - ladder i false * ladder i true

theorem xh (i : S) : (sx i)ᴴ = sx i := by simp [sx,ladder_adj,add_comm]
theorem yh (i : S) : (sy i)ᴴ = -sy i := by simp [sy,ladder_adj]
theorem zh (i : S) : (sz i)ᴴ = sz i := by simp [sz,hop_adj,ladder_adj]

theorem xx (i : S) : sx i * sx i = 1 := by
  simp only [sx,add_mul,mul_add,ladder_nilpotent,zero_add,add_zero]
  rw [add_comm]
  exact anti_commute i

theorem yy (i : S) : sy i * sy i = -1 := by
  simp only [sy,sub_mul,mul_sub,ladder_nilpotent,zero_sub,sub_zero]
  rw [← anti_commute i]
  unfold hop
  abel

theorem xy (i : S) : sx i * sy i = sz i := by
  simp only [sx,sy,sz,hop,add_mul,mul_sub,ladder_nilpotent]
  abel

theorem yx (i : S) : sy i * sx i = -sz i := by
  simp only [sx,sy,sz,hop,sub_mul,mul_add,ladder_nilpotent]
  abel

theorem xz (i : S) : sx i * sz i = sy i := by rw [← xy,← mul_assoc,xx,one_mul]
theorem zy (i : S) : sz i * sy i = -sx i := by rw [← xy,mul_assoc,yy,mul_neg,mul_one]

theorem zx (i : S) : sz i * sx i = -sy i := by
  conv_lhs => lhs; rw [← xy]
  rw [mul_assoc,yx,mul_neg,xz]

theorem yz (i : S) : sy i * sz i = sx i := by
  conv_lhs => rhs; rw [← xy]
  rw [← mul_assoc,yx,neg_mul,zy,neg_neg]

theorem zz (i : S) : sz i * sz i = 1 := by
  conv_lhs => lhs; rw [← xy]
  rw [mul_assoc,yz,xx]

theorem sz_eq (i : S) : sz i = (2:ℝ) • hop i i - 1 := by
  rw [sz,show (2:ℝ) • hop i i = hop i i + hop i i by rw [two_smul],← anti_commute i]
  unfold hop
  abel

theorem ll (h : i ≠ j) (b d) : Commute (ladder i b) (ladder j d) :=
  ladder_commute h b d

theorem xl (h : i ≠ j) (b) : Commute (sx i) (ladder j b) := (ll h _ _).add_left (ll h _ _)
theorem yl (h : i ≠ j) (b) : Commute (sy i) (ladder j b) := (ll h _ _).sub_left (ll h _ _)
theorem xs (h : i ≠ j) : Commute (sx i) (sx j) := (xl h _).add_right (xl h _)
theorem ys (h : i ≠ j) : Commute (sy i) (sy j) := (yl h _).sub_right (yl h _)
theorem xc (h : i ≠ j) : Commute (sx i) (sy j) := (xl h _).sub_right (xl h _)
theorem xf (h : i ≠ j) : Commute (sx i) (sz j) := by
  rw [← xy]; exact (xs h).mul_right (xc h)
theorem yf (h : i ≠ j) : Commute (sy i) (sz j) := by
  rw [← xy]; exact (xc h.symm).symm.mul_right (ys h)
theorem zs (h : i ≠ j) : Commute (sz i) (sz j) := by
  simpa only [xy] using (xf h).mul_left (yf h)


end Iso

end XY.Square.Pulse
