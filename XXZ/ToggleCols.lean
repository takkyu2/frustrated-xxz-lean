module

public import XXZ.DiagDir

/-!
# Comparing every one-site insertion with all other legal insertions
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Selection

open Switch XY.Square.Dynamic Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

open Real
variable {X ι κ : Type} [Fintype X] [Fintype ι] [Fintype κ]
variable {v : ι → Wave X} {σ τ : Config X} {m : Table X}

def active (x : κ → X) (b : Bool) (σ : Config X) := univ.filter fun i => σ (x i) = !b

def traced (v : ι → Wave X) (e : κ ↪ ι) (x : κ → X) (b : Bool) (σ : Config X) :=
  ∑ i ∈ active x b σ, ‖v (e i) (toggle (x i) σ)‖

def diagonalSq (v : ι → Wave X) (e : κ ↪ ι) (x : κ → X) (b : Bool) (σ : Config X) :=
  ∑ i ∈ active x b σ, ‖v (e i) (toggle (x i) σ)‖^2

def columnSum (m : Table X) (x : κ → X) (b : Bool) (σ : Config X) :=
  ∑ i ∈ active x b σ, rad m (toggle (x i) σ)

def faults (m : Table X) (x : κ → X) (b : Bool) (σ : Config X) :=
  ∑ i ∈ active x b σ, ∑ j ∈ active x b σ, fault m (toggle (x i) σ) (toggle (x j) σ)

theorem diagonal_total (v : ι → Wave X) (e : κ ↪ ι) (x : κ → X) (b : Bool)
    (hu : ∑ i, mass (v i) = 1) : ∑ σ, diagonalSq v e x b σ ≤ 1 := by
  calc
    _ ≤ ∑ σ, ∑ i, ‖v (e i) (flipPerm (x i) σ)‖^2 := sum_le_sum fun _ _ =>
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ = ∑ i, mass (v (e i)) := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => Equiv.sum_comp (flipPerm (x i)) (fun σ => ‖v (e i) σ‖^2)
    _ ≤ 1 := by
      rw [← hu,← sum_map univ e (fun i => mass (v i))]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => mass_nonneg _)

omit [Fintype X] in
theorem toggle_flip [DecidableEq X] (i j : X) (σ : Config X) (h : σ i = σ j) :
    Diag.flip i j (toggle i σ) = toggle j σ := by
  funext z
  change (toggle i σ) (Equiv.swap i j z) = _
  by_cases hi : z = i
  · subst z
    by_cases hj : i = j
    · simp [hj]
    simp [toggle,h,hj,Ne.symm hj]
  by_cases hj : z = j
  · simp [hj,toggle,h]
  simp [Equiv.swap_apply_of_ne_of_ne hi hj,toggle,hi,hj]

theorem faults_total [DecidableEq X] (m : Table X) (x : κ → X) (b : Bool) :
    (∑ σ, faults m x b σ) ≤
      ∑ i, ∑ j, ∑ τ, fault m τ (Diag.flip (x i) (x j) τ) := by
  calc
    _ ≤ ∑ σ, ∑ i, ∑ j, fault m (flipPerm (x i) σ)
        (Diag.flip (x i) (x j) (flipPerm (x i) σ)) := by
      refine sum_le_sum fun σ _ => ?_
      unfold faults
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (active x b σ))
        (fun _ _ _ => sum_nonneg fun _ _ => fault_nn ..))
      refine sum_le_sum fun i hi => ?_
      apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ (active x b σ))
        (fun _ _ _ => fault_nn ..))
      exact sum_le_sum fun j hj => le_of_eq (by
        have he := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
        change _ = fault m (toggle (x i) σ) (Diag.flip (x i) (x j) (toggle (x i) σ))
        rw [toggle_flip _ _ _ he])
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun j _ => Equiv.sum_comp (flipPerm (x i))
        (fun σ => fault m σ (Diag.flip (x i) (x j) σ))

theorem sqrt_add_le (x y : ℝ) : √(x+y) ≤ √x + √y := by
  have hs (a : ℝ) : a ≤ √a ^ 2 := by
    rcases le_total 0 a with h|h
    · exact (sq_sqrt h).ge
    exact h.trans (sq_nonneg _)
  apply (Real.sqrt_le_iff).mpr
  exact ⟨by positivity,by
    nlinarith only [hs x,hs y,mul_nonneg (sqrt_nonneg x) (sqrt_nonneg y)]⟩

theorem trace_le (v : ι → Wave X) (e : κ ↪ ι) (x : κ → X) (b : Bool) (σ) :
    traced v e x b σ ≤ √(√(diagonalSq v e x b σ) * columnSum (family v) x b σ) +
      √(faults (family v) x b σ) :=
  (le_sqrt_of_sq_le (diagonal_dir v e (active x b σ) (fun i => toggle (x i) σ))).trans
    (sqrt_add_le ..)

end XY.Square.Selection
