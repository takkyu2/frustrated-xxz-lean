module

public import XXZ.WallCount
public import XXZ.Plateau

/-!
# The full spin Hamiltonian in wall variables, with its scalar energy shift
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls

open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator symmDiff

variable {L : ℕ} {K h t μ b : ℝ} {σ τ : Config (Site L)} {ψ : Wave (Site L)}

def center (t K : ℝ) (L : ℕ) :=
  hamiltonian t K (2*K) L + ((K * volume L : ℝ):ℂ) • (1 : Op (Site L))

def rotate (e : Edge L) : Op (Site L) :=
  Matrix.of fun σ τ => if e ∉ walls σ ∧ switch e σ = τ then 1 else 0

theorem rotate_mv (e : Edge L) (ψ : Wave (Site L)) (σ : Config (Site L)) :
    (rotate e *ᵥ ψ) σ = if e ∈ walls σ then 0 else ψ (switch e σ) := by
  by_cases he : e ∈ walls σ <;> simp only [mulVec_apply,dotProduct,row_apply,rotate,of_apply,
    he,not_true_eq_false,not_false_eq_true,true_and,false_and,ite_true,ite_false,zero_mul,
    ite_mul,one_mul,sum_ite_eq,mem_univ,sum_const_zero]

theorem full_eq (t K μ : ℝ) (L : ℕ) :
    hamiltonian t K μ L =
      diagonal (fun σ : Config (Site L) => ((K * ∑ e, double σ e - μ * countBits σ : ℝ):ℂ)) -
      (t:ℂ) • ∑ e : Edge L, rotate e := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext σ
  have he : (∑ x, if σ x then ψ σ else 0) = (countBits σ:ℂ) * ψ σ := by
    rw [countBits,Int.cast_sum,sum_mul]
    apply sum_congr rfl
    intro x _
    cases σ x <;> simp [deltaBit]
  have hd : (∑ x, ∑ a, if σ x ∧ σ (x+project L (step a)) then ψ σ else 0) =
      ((∑ e, double σ e : ℝ):ℂ) * ψ σ := by
    rw [Fintype.sum_prod_type (f := double σ),Complex.ofReal_sum,sum_mul]
    apply sum_congr rfl
    intro x _
    rw [Complex.ofReal_sum,sum_mul]
    apply sum_congr rfl
    intro d _
    by_cases hp : σ x ∧ σ (x+project L (step d)) <;> simp [double,tip,hp]
  have hr (e : Edge L) : (rotate e *ᵥ ψ) σ = swapWeight L σ ψ e.1 e.2 := by
    rw [rotate_mv,swapWeight]
    simp [switch,tip]
  simp only [hamiltonian_add,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.sub_mulVec,Pi.add_apply,
    Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hamiltonian_action,interaction,Matrix.sum_mulVec,
    Finset.sum_apply,densityBond,occupation_action,mulVec_diagonal,hr,hd]
  simp only [sum_sub_distrib,← Finset.mul_sum,he]
  rw [Fintype.sum_prod_type (f := fun e : Edge L => swapWeight L σ ψ e.1 e.2)]
  push_cast
  ring

theorem center_eq (t K : ℝ) (L : ℕ) :
    center t K L = diagonal (fun σ : Config (Site L) => ((K/2 * (walls σ).card : ℝ):ℂ)) -
      (t:ℂ) • ∑ e : Edge L, rotate e := by
  have he (σ : Config (Site L)) :
      K/2*(walls σ).card = K * ∑ e, double σ e - 2*K*countBits σ + K*volume L := by
    rw [wall_cost]
    ring
  rw [center,full_eq,sub_add_eq_add_sub]
  congr 1
  ext σ τ
  by_cases h : σ = τ
  · subst τ
    rw [Matrix.add_apply,Matrix.smul_apply,Matrix.one_apply_eq,diagonal_apply_eq,
      diagonal_apply_eq,he,Complex.ofReal_add,smul_eq_mul,mul_one]
  · simp [Matrix.add_apply,Matrix.smul_apply,h]

end XY.Square.Walls
