module

public import J1J2.SeamSigns
public import J1J2.SeamChecked

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

namespace Seam

open XY Matrix Finset SquareBand
open scoped MatrixOrder

open XY.Square XY.Square.Neel

open Trial.Double

open Letter

attribute [-instance] XY.Square.Selection.outcomeFintype

theorem panel_trace (D : Strip.Mat (Labels Row 2)) (w : Signal Panel) :
    moment (table coords D) (transmit w) =
      ∑ σ, ((D (reshape w σ) σ:ℝ):ℂ) * (factor w (coords σ) : ℂ) := by
  rw [expectation,value,sum_comm]
  apply sum_congr rfl
  intro σ _
  simp only [entry,reshape_ok,Equiv.apply_eq_iff_eq,mul_ite,mul_zero,
    sum_ite_eq',mem_univ,ite_true]

def columns : Labels Row 2 ≃ Config Row × Config Row where
  toFun σ := (σ 0,σ 1)
  invFun p := ![p.1,p.2]
  left_inv σ := by funext i; fin_cases i <;> rfl
  right_inv p := rfl

variable {d : Type} [Fintype d] [DecidableEq d] (T : Config Row → Strip.Mat d)
  (p : d → ℝ) (s : ℝ)

def front (w : Strand) :=
  ∑ σ : Config Row, (factor w σ:ℝ) •
    ((T (flipped w σ))ᴴ * diagonal p * T σ)

def rear (w : Strand) :=
  ∑ σ : Config Row, (factor w σ:ℝ) •
    (T σ * (T (flipped w σ))ᴴ)

theorem run2 (σ : Labels Row 2) :
    Strip.run T 2 σ = T (σ 0) * T (σ 1) := by
  simp [Strip.run,List.ofFn_succ]

theorem trace_rows (w : Signal Panel) (σ : Labels Row 2) :
    Strip.density (Strip.run T 2) (diagonal p) (reshape w σ) σ =
      (((T (flipped (restrictCol 0 w) (σ 0)))ᴴ * diagonal p * T (σ 0)) *
        (T (σ 1) * (T (flipped (restrictCol 1 w) (σ 1)))ᴴ)).trace := by
  rw [Strip.density,Matrix.of_apply,run2,run2,conjTranspose_mul,Matrix.mul_assoc,
    Matrix.mul_assoc,trace_mul_comm]
  simp only [reshape,Matrix.mul_assoc]

set_option maxHeartbeats 600000 in
theorem evaluate (w : Signal Panel) :
    moment (kept T p s) (transmit w) =
      ((s^4 * (front T p (restrictCol 0 w) * rear T (restrictCol 1 w)).trace:ℝ):ℂ) := by
  rw [kept,Strip.density_scale,panel_trace,← Equiv.sum_comp columns.symm,Fintype.sum_prod_type]
  simp only [Matrix.smul_apply,smul_eq_mul,trace_rows,factors,front,rear,
    Finset.sum_mul,Finset.mul_sum,trace_sum,Complex.ofReal_sum]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  apply sum_congr rfl
  intro τ _
  simp only [Matrix.smul_mul,Matrix.mul_smul,trace_smul,smul_eq_mul,
    show columns.symm (σ,τ) 0 = σ from rfl, show columns.symm (σ,τ) 1 = τ from rfl]
  push_cast
  ring

end Seam

end FrustratedXXZ
