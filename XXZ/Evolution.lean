module

public import XXZ.EdgeSpin
public import Mathlib.Tactic.Module

/-!
# Disk-stable finite evolution throughout the closed easy plane
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Disk

open NormedSpace Finset
open scoped Matrix.Norms.Operator

variable {X : Type} [Fintype X] [DecidableEq X]

def conjugate : Op X →+* Op X where
  toFun := changeBasis
  map_zero' := by simp [changeBasis]
  map_one' := basis_one
  map_add' := basis_add
  map_mul' := basis_mul

omit [DecidableEq X] in
theorem basis_exp (A : Op X) : changeBasis (exp A) = exp (changeBasis A) := by
  have hc : Continuous (conjugate (X := X)) := by
    change Continuous (fun A : Op X => changeBasis A)
    unfold changeBasis
    fun_prop
  exact map_exp conjugate hc A

theorem physical_bond {i j : X} (h : i ≠ j) {t K : ℝ} (ht : 0 ≤ t) (hk : |K| ≤ 2*t) :
    Generates (changeBasis ((t:ℂ) • (hop i j + hop j i) - (K:ℂ) • (hop i i * hop j j))) := by
  have he := (edge_gen h ht hk).add ((number_gen i (-(K/2))).add (number_gen j (-(K/2))))
  rw [← basis_add,← basis_add] at he
  convert he using 2
  unfold tilt
  push_cast
  module

theorem field_gen {t K β : ℝ} (ht : 0 ≤ t) (hk : |K| ≤ 2*t) (μ h : ℝ) (hb : 0 ≤ β) (L : ℕ) :
    Generates (changeBasis ((-(β:ℂ)) • fieldOp t K μ h L)) := by
  have e : (-(β:ℂ)) • fieldOp t K μ h L =
      (∑ x, ∑ a, (((β*t:ℝ):ℂ) • (bond L x a + (bond L x a)ᴴ)
        - ((β*K:ℝ):ℂ) • densityBond L x a)) +
      (∑ x : Site L, (((β*μ:ℝ):ℂ) • hop x x)) +
      (∑ x : Site L, (((β*h:ℝ):ℂ) • ladder x false + ((β*h:ℝ):ℂ) • ladder x true)) := by
    simp only [fieldOp,hamiltonian,interaction,XY.transverse,ladder_adj,Bool.not_false,
      smul_add,smul_sub,smul_sum,sum_sub_distrib,sum_add_distrib,smul_smul,Complex.ofReal_mul]
    simp only [← smul_add,← smul_sum]
    module
  rw [e,basis_add,basis_add,basis_sum,basis_sum,basis_sum]
  apply Generates.add
  · apply Generates.add
    · apply Generates.sum
      intro x _
      rw [basis_sum]
      apply Generates.sum
      intro a _
      rw [bond,hop_adj]
      apply physical_bond (neighbor_ne _ _ _) (mul_nonneg hb ht)
      rw [abs_mul,abs_of_nonneg hb]
      linarith only [mul_le_mul_of_nonneg_left hk hb]
    exact Generates.sum _ fun x _ => number_gen _ _
  apply Generates.sum
  intro x _
  rw [basis_add]
  exact (destroy_gen _ (by simp)).add (create_gen _ (by simp))

theorem stable_exp {t K β : ℝ} (ht : 0 ≤ t) (hk : |K| ≤ 2*t) (μ h : ℝ) (hb : 0 ≤ β) (L : ℕ) :
    Stable (changeBasis (exp ((-(β:ℂ)) • fieldOp t K μ h L))) := by
  rw [basis_exp]
  exact (field_gen ht hk μ h hb L).exp

end XY.Square.Disk
