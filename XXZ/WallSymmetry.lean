module

public import XXZ.WallControl

/-!
# Equivariance of the vacuum equation
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls

open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator symmDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev relabelMat (p : Equiv.Perm ι) := Matrix.reindexAlgEquiv ℂ ℂ p.finsetCongr

def move (D : ι → Index ι) (v : Coeff ι) (e : ι) :=
  changeBase (field v) (flip D e)

def update (D : ι → Index ι) (a : ℝ) (v : Coeff ι) : Coeff ι :=
  fun F => (a:ℂ) * ∑ e, move D v e ∅ F

theorem rename (p : Equiv.Perm ι) (A : Mat ι) (F G : Index ι) :
    relabelMat p A (p.finsetCongr F) (p.finsetCongr G) = A F G := by
  simp only [relabelMat,coe_reindexAlgEquiv,reindex_apply,submatrix_apply,Equiv.symm_apply_apply]

theorem rename_cr (p : Equiv.Perm ι) (F : Index ι) :
    relabelMat p (create F) = create (p.finsetCongr F) := by
  apply Matrix.ext
  intro X Y
  obtain ⟨A,rfl⟩ := p.finsetCongr.surjective X
  obtain ⟨B,rfl⟩ := p.finsetCongr.surjective Y
  rw [rename]
  simp [create,Equiv.finsetCongr_apply,← map_union]

theorem rename_fl {p : Equiv.Perm ι} {D : ι → Index ι} (hp : Action D p) (e : ι) :
    relabelMat p (flip D e) = flip D (p e) := by
  apply Matrix.ext
  intro X Y
  obtain ⟨A,rfl⟩ := p.finsetCongr.surjective X
  obtain ⟨B,rfl⟩ := p.finsetCongr.surjective Y
  rw [rename]
  have hs : p.finsetCongr A ∆ D (p e) = p.finsetCongr (A ∆ D e) := by
    rw [← hp e]
    ext x
    obtain ⟨x,rfl⟩ := p.surjective x
    simp [mem_symmDiff,Equiv.finsetCongr_apply]
  simp only [flip,of_apply,hs,Equiv.apply_eq_iff_eq]
  simp [Equiv.finsetCongr_apply]

theorem rename_field {p : Equiv.Perm ι} {D : ι → Index ι} {v : Coeff ι}
    (hp : Action D p) (hi : Invariant D v) : relabelMat p (field v) = field v := by
  rw [field,locals,map_sum]
  apply Fintype.sum_equiv p.finsetCongr
  intro F
  rw [map_smul,rename_cr,hi p hp]
  simp [Equiv.finsetCongr_apply]

theorem rename_move {p : Equiv.Perm ι} {D : ι → Index ι} {v : Coeff ι}
    (hp : Action D p) (hi : Invariant D v) (e : ι) :
    relabelMat p (move D v e) = move D v (p e) := by
  have hc : Continuous (relabelMat p) := (relabelMat p).toLinearMap.continuous_of_finiteDimensional
  have he (M : Mat ι) : relabelMat p (exp M) = exp (relabelMat p M) :=
    NormedSpace.map_exp (relabelMat p) hc M
  simp only [move,changeBase,map_mul,he,map_neg,rename_field hp hi,rename_fl hp]

theorem preserved {D : ι → Index ι} {v : Coeff ι} (a : ℝ)
    (hi : Invariant D v) : Invariant D (update D a v) := by
  intro p hp F
  unfold update
  congr 1
  symm
  apply Fintype.sum_equiv p
  intro e
  have hh := rename p (move D v e) ∅ F
  rw [rename_move hp hi,show p.finsetCongr ∅ = ∅ by rfl] at hh
  exact hh.symm

end XY.Square.Walls
