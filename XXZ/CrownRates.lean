module

public import XXZ.CrownTilt

/-!
# Exponential and small-probability bounds with deterministic time masks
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


variable {n : ℕ} [NeZero n] {u v : Story L n} {i j : Fin n}

variable {δ : ℝ} {F : Story L n → ℝ}

def accept (D : Fin n → Finset (Record L)) (i : Fin n) : Letter L → ℝ
  | none => 0
  | some m => if m ∈ D i then 1 else 0

def hits (D : Fin n → Finset (Record L)) (u : Story L n) :=
  ∑ i, accept D i (u i)

def intensity (t K δ : ℝ) (D : Fin n → Finset (Record L)) :=
  ∑ i, ∑ m ∈ D i, δ * rate t K m

omit [NeZero n] in
theorem accept_exp (D : Fin n → Finset (Record L)) (s : ℝ) (i : Fin n) (l : Letter L) :
    Real.exp (s * accept D i l) = 1 + (Real.exp s - 1) * accept D i l := by
  cases l with
  | none => simp [accept]
  | some m => by_cases h : m ∈ D i <;> simp [accept,h]

omit [NeZero n] in
theorem accept_cost (D : Fin n → Finset (Record L)) (s : ℝ) :
    ∑ i, addCost t K δ (fun l => (Real.exp s - 1) * accept D i l) =
      2 * (Real.exp s - 1) * intensity t K δ D := by
  rw [intensity,Finset.mul_sum]
  refine sum_congr rfl fun i _ => ?_
  simp only [addCost,accept,mul_ite,mul_zero,mul_one,← sum_filter,
    show univ.filter (· ∈ D i) = D i by ext; simp,Finset.mul_sum]
  apply sum_congr rfl
  intros; ring

variable (ht : 0 < t) (hk : 2*t < K) (hd : 0 < δ)
include ht hk hd

theorem mgf (D : Fin n → Finset (Record L)) (s : ℝ) (hs : 0 ≤ s) :
    total t K δ (fun u => Real.exp (s * hits D u)) ≤
      total t K δ (fun _ : Story L n => 1) * Real.exp (2*(Real.exp s - 1) * intensity t K δ D) := by
  have h₀ (i : Fin n) : (Real.exp s - 1) * accept D i none = 0 := by simp [accept]
  have hz (i : Fin n) (l : Letter L) : 0 ≤ (Real.exp s - 1) * accept D i l := by
    apply mul_nonneg (sub_nonneg.mpr (Real.one_le_exp_iff.mpr hs))
    cases l <;> simp [accept]
    split <;> simp
  have h := all_tilt ht hk hd univ (F:=fun _ : Story L n => 1) (fun _ => zero_le_one)
    (fun _ _ _ _ _ => rfl) (fun i l => (Real.exp s - 1) * accept D i l) h₀ hz
  simp only [one_mul,accept_cost] at h
  simp only [hits,Finset.mul_sum,Real.exp_sum,accept_exp]
  exact h

end XY.Square.Crown
