module

public import XXZ.Pauli

/-!
# Algebra of the isotropic bond and its transverse commutator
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

def edge (i j : S) := hop i j + hop j i + Disk.tilt i j
def jy (i j : S) := sy i * sz j + sz i * sy j
def jx (i j : S) := sx i * sz j + sz i * sx j

theorem jy_flip (h : i ≠ j) : jy i j = jy j i := by
  rw [jy,jy,(yf h).eq,← (yf h.symm).eq,add_comm]

theorem jx_flip (h : i ≠ j) : jx i j = jx j i := by
  rw [jx,jx,(xf h).eq,← (xf h.symm).eq,add_comm]

theorem jy_star (h : i ≠ j) : (jy i j)ᴴ = -jy i j := by
  rw [jy,conjTranspose_add,conjTranspose_mul,conjTranspose_mul,yh,zh,zh,yh,
    mul_neg,neg_mul,← (yf h).eq,(yf h.symm).eq]
  simp [add_comm]

theorem edge_flip (i j : S) : edge i j = edge j i := by
  rw [edge,edge,Disk.tilt,Disk.tilt,occupation_commute i j,add_comm (hop i i),add_comm (hop i j)]

theorem edge_star (i j : S) : (edge i j)ᴴ = edge i j := by
  simp only [edge,Disk.tilt,conjTranspose_add,conjTranspose_mul,conjTranspose_sub,
    conjTranspose_smul,hop_adj,star_ofNat]
  rw [occupation_commute j i,add_comm (hop j i)]

theorem double_edge (h : i ≠ j) :
    edge i j + edge i j = 1 + sx i * sx j - sy i * sy j - sz i * sz j := by
  rw [edge,Disk.tilt,sz_eq,sz_eq,sub_mul,mul_sub,one_mul,mul_one,
    smul_mul_assoc,mul_smul_comm]
  have ht : sx i * sx j - sy i * sy j = hop i j + hop j i + (hop i j + hop j i) := by
    simp only [sx,sy,hop,add_mul,mul_add,sub_mul,mul_sub,ladder_commute h.symm true false]
    abel
  rw [add_sub_assoc (1:Op S) (sx i * sx j),ht]
  simp only [two_smul]
  abel

theorem comm_edge (h : i ≠ j) : edge i j * sx i - sx i * edge i j = jy i j := by
  have he : (edge i j + edge i j) * sx i - sx i * (edge i j + edge i j) = jy i j + jy i j := by
    rw [double_edge h,sub_mul,sub_mul,add_mul,one_mul,mul_sub,mul_sub,mul_add,mul_one,
      mul_assoc (sx i) (sx j),(xs h.symm).eq,← mul_assoc,xx,one_mul,
      mul_assoc (sy i) (sy j),← (xc h).eq,← mul_assoc,yx,
      mul_assoc (sz i) (sz j),← (xf h).eq,← mul_assoc,zx,
      ← mul_assoc (sx i) (sy i),xy,
      ← mul_assoc (sx i) (sz i),xz,neg_mul,neg_mul,jy]
    abel
  rw [add_mul,mul_add,add_sub_add_comm] at he
  have hi (a : Op S) : (1/2:ℝ) • (a+a) = a := by module
  simpa only [hi] using congrArg ((1/2:ℝ) • ·) he

theorem edge_twist (h : i ≠ j) :
    sx i * edge i j * sx i = 1 + sx i * sx j - edge i j := by
  have he := congrArg (sx i * ·) (comm_edge h)
  rw [mul_sub,← mul_assoc,← mul_assoc,xx,one_mul,jy,mul_add,← mul_assoc,xy,
    ← mul_assoc (sx i),xz] at he
  have hh := double_edge h
  rw [sub_sub] at hh
  rw [sub_eq_iff_eq_add.mp he,sub_eq_iff_eq_add.mp hh.symm]
  abel


end Iso

end XY.Square.Pulse
