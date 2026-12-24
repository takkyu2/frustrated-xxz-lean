module

public import XXZ.CrownInsert

/-!
# Transport of bounded nonnegative tests between individual letter fibers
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


variable {n : ℕ} {u v : Story L n} {i : Fin n} {m : Record L} {δ : ℝ}

def sector (i : Fin n) (l : Letter L) := univ.filter (fun u : Story L n => u i = l)

theorem sector_sum (F : Story L n → ℝ) (i : Fin n) (a b : Letter L) :
    ∑ u ∈ sector i a, F (change u i b) = ∑ u ∈ sector i b, F u := by
  apply sum_bij' (fun u _ => change u i b) (fun v _ => change v i a)
  · intro u _; simp [sector]
  · intro v _; simp [sector]
  · intro u hu
    have hh := (mem_filter.mp hu).2
    simp [change,← hh]
  · intro v hv
    have hh := (mem_filter.mp hv).2
    simp [change,← hh]
  intro _ _; rfl

theorem sum_by_time (F : Story L n → ℝ) (i : Fin n) :
    ∑ u, F u = ∑ l : Letter L, ∑ u ∈ sector i l, F u := by
  simp only [sector,sum_filter]
  rw [sum_comm (f := fun l u => if u i = l then F u else 0)]
  simp

variable [NeZero n]

def pay (t K δ : ℝ) (F : Story L n → ℝ) (i : Fin n) (l : Letter L) :=
  ∑ u ∈ sector i l, weight t K δ u * F u

theorem compare_letter (ht : 0 < t) (hk : 2*t < K) (hd : 0 < δ)
    (F : Story L n → ℝ) (hf : ∀ u, 0 ≤ F u)
    (fixed : ∀ u, u i = none → F (change u i (some m)) = F u) :
    (δ * rate t K m / 2) * pay t K δ F i none ≤ pay t K δ F i (some m) ∧
    pay t K δ F i (some m) ≤ (2 * (δ * rate t K m)) * pay t K δ F i none := by
  unfold pay
  rw [← sector_sum _ i none (some m),Finset.mul_sum,Finset.mul_sum]
  constructor <;> apply sum_le_sum <;> intro u hu <;>
    have hi := (mem_filter.mp hu).2 <;>
    have hh := insert_weight ht hk hd hi (change_self u i (some m))
      (fun j hj => (change_other hj _).symm) <;>
    rw [fixed u hi,← mul_assoc]
  · exact mul_le_mul_of_nonneg_right hh.1 (hf u)
  · exact mul_le_mul_of_nonneg_right hh.2 (hf u)

end XY.Square.Crown
