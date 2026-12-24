module

public import XXZ.RebateBond
public import XXZ.RebateTest

/-!
# Localization of the first energy derivative of either spin component
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Momentum

open Finset Matrix Instrument Pulse.Axis

variable {L n j : ℕ} {t K r s a b A B C D J x y z : ℝ}
  {m : ℤ} {ψ : Wave (Site L)} {q : Bool} {p : Site L} {ω : State}

def along (q : Bool) (t K : ℝ) (i : Site L) (b : Bool) :=
  force q t K i (i + project L (step b)) + force q t K i (i - project L (step b))

theorem along_eq (q : Bool) (t K : ℝ) (i : Site L) (b : Bool) :
    ∑ j : Site L, adOp (bareAxis q i) (indexed L (piece t K (2*K)) (j,b)) = along q t K i b := by
  have he (j : Site L) : i = j + project L (step b) ↔ i - project L (step b) = j :=
    sub_eq_iff_eq_add.symm
  simp only [indexed,torque (neighbor_ne L _ _),sum_add_distrib,he,sum_ite_eq,mem_univ,
    ite_true,along,sub_add_cancel]

theorem total_force (q : Bool) (t K : ℝ) (i : Site L) :
    adOp (bareAxis q i) (hamiltonian t K (2*K) L) =
      along q t K i true + along q t K i false := by
  rw [box_eq,ad_sum,Fintype.sum_prod_type,sum_comm,Fintype.sum_bool,along_eq,along_eq]

theorem second_local (hg : Ground t K (2*K) L ψ) (i : Site L) (q : Bool) :
    second (axis q i) (liftCost t K ψ) ψ =
      mass ((along q t K i true + along q t K i false) *ᵥ ψ) := by
  let H := hamiltonian t K (2*K) L
  have hv (P : Op (Site L)) :
      liftCost t K ψ *ᵥ P *ᵥ ψ = -(adOp P H *ᵥ ψ) := by
    rw [liftCost,shifted,sub_mulVec,smul_mulVec,one_mulVec,adOp,sub_mulVec,
      ← mulVec_mulVec,← mulVec_mulVec,show H *ᵥ ψ = _ from hg.eigen,
      Matrix.mulVec_smul,neg_sub]
  have hn (P : Op (Site L)) :
      second P (liftCost t K ψ) ψ = mass (adOp P H *ᵥ ψ) := by simp [second,hv,mass]
  rw [hn,← total_force]
  cases q
  · rfl
  simp only [H,axis,ite_true,bareAxis,smul_ad,Matrix.smul_mulVec,mass_smul,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,sq (color L i),color_unit,one_mul]

end XY.Square.Momentum
