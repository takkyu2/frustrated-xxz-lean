module

public import XXZ.Singlet

/-!
# Squares, anticommutators and local action of a transverse twist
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

theorem tensor_reorder {A B C D : Op S} (h : Commute B C) :
    A*B*(C*D) = A*C*(B*D) := by
  rw [← mul_assoc, mul_assoc A, h.eq,← mul_assoc, mul_assoc]

theorem flow_sq (h : i ≠ j) :
    jy i j * jy i j = -(1+1) - (sx i*sx j + sx i*sx j) := by
  rw [jy,mul_add,add_mul,add_mul,tensor_reorder (yf h).symm,tensor_reorder (ys h.symm),
    tensor_reorder (zs h.symm),tensor_reorder (yf h.symm)]
  simp only [zz,yy,zy,yz,neg_mul,mul_neg,mul_one]
  abel

theorem flow_left (h : i ≠ j) :
    jy i j * sy i + sy i * jy i j = -(sz j + sz j) := by
  rw [jy,add_mul,mul_add,mul_assoc (sy i) (sz j),← (yf h).eq,← mul_assoc,
    mul_assoc (sz i) (sy j),(ys h.symm).eq,← mul_assoc (sz i),zy,
    ← mul_assoc (sy i) (sz i),yy,yz]
  simp only [neg_mul,one_mul]
  abel

theorem flow_right (h : i ≠ j) :
    jy i j * sy j + sy j * jy i j = -(sz i + sz i) := by
  rw [jy_flip h,flow_left h.symm]

theorem flow_shift (h : i ≠ j) (c : ℝ) :
    (jy i j - c • sy i)ᴴ * (jy i j - c • sy i) =
    (1+1) + (sx i*sx j + sx i*sx j) - c • (sz j+sz j) + c^2 • (1:Op S) := by
  have he := flow_left h
  have hx : (jy i j - c • sy i)ᴴ = -(jy i j - c • sy i) := by
    rw [conjTranspose_sub,conjTranspose_smul,star_trivial,yh,jy_star h,smul_neg]
    abel
  rw [hx,neg_mul,sub_mul,mul_sub,mul_sub]
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul,flow_sq h,yy]
  rw [← neg_neg (sz j + sz j),← he,pow_two]
  module


end Iso

end XY.Square.Pulse
