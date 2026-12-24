module

public import XXZ.CrownBonds

/-!
# The centered charge moment represents the entire thermal trace
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Crown

open Walls Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator

variable {t K h β a c C ρ : ℝ} {L R : ℕ}

variable {σ τ : Config (Site L)} {e : Edge L}


def raw (t K β : ℝ) (L : ℕ) : Op (Site L) := exp ((β:ℂ) • evolution t K L)

def particle (σ : Config (Site L)) : ℝ := (countBits σ : ℝ) - volume L / 2

def moment (t K h β : ℝ) (L : ℕ) :=
  ∑ σ : Config (Site L), (raw t K β L σ σ).re * Real.exp (β*h*particle σ)

theorem hamiltonian_split (t K h : ℝ) (L : ℕ) :
    -hamiltonian t K (2*K+h) L = evolution t K L + (h:ℂ) • number L := by
  rw [evolution_eq,full_eq,full_eq,number]
  simp only [← diagonal_smul,neg_sub]
  ext σ τ
  by_cases hs : σ = τ
  · subst τ
    simp only [Matrix.sub_apply,Matrix.add_apply,diagonal_apply_eq,Pi.smul_apply,smul_eq_mul]
    push_cast
    ring
  simp [hs]

theorem split_exp (t K h β : ℝ) (L : ℕ) :
    exp ((-(β:ℂ)) • hamiltonian t K (2*K+h) L) =
      raw t K β L * diagonal (fun σ => (Real.exp (β*h*countBits σ):ℂ)) := by
  rw [neg_smul,← smul_neg,hamiltonian_split,smul_add,smul_smul,
    Matrix.exp_add_of_commute _ _ (((commute t K L).smul_left _).smul_right _)]
  rw [number,← diagonal_smul,Matrix.exp_diagonal,raw]
  congr 2
  funext i
  rw [Pi.coe_exp,Pi.smul_apply,smul_eq_mul,Complex.ofReal_exp,Complex.exp_eq_exp_ℂ]
  push_cast
  rfl

theorem as_moment (t K h β : ℝ) (L : ℕ) :
    Heat.Z β (hamiltonian t K (2*K+h) L) =
      moment t K h β L * Real.exp (β*h*(volume L/2)) := by
  rw [Heat.Z,split_exp,Matrix.trace,Complex.re_sum,moment,Finset.sum_mul]
  refine sum_congr rfl fun σ _ => ?_
  rw [diag_apply,Matrix.mul_diagonal,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero,mul_assoc _ (Real.exp _) _,← Real.exp_add]
  rw [particle,show β*h*((countBits σ:ℝ)-volume L/2) + β*h*(volume L/2) =
    β*h*(countBits σ:ℝ) by ring]

theorem moment_zero (t K β : ℝ) (L : ℕ) :
    Heat.Z β (hamiltonian t K (2*K) L) = moment t K 0 β L := by
  simpa using as_moment t K 0 β L

theorem moment_pos (t K h β : ℝ) (L : ℕ) : 0 < moment t K h β L := by
  have hz := Heat.Z_pos (hamiltonian_hermitian t K (2*K+h) L) β
  rw [as_moment] at hz
  exact pos_of_mul_pos_left hz (Real.exp_pos _).le

end XY.Square.Crown
