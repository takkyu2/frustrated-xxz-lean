module

public import XXZ.Sheet.Strip.Reset

/-!
# Stationary completion by uniform scaling

The completed column emits the original physical symbol. Its additional
classical label is discarded. Along the path with no extra outcomes the
amplitudes therefore agree with the trial tensors up to a common scalar.
-/
@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate

namespace SquareBand

namespace Strip

open Matrix Finset
open scoped MatrixOrder

variable {d f k : Type} [Fintype d] [Fintype f] [Fintype k]

def gram (t : f → Mat d) : Mat d := ∑ i, t i * (t i)ᴴ

def push (t : f → Mat d) (ρ : Mat d) : Mat d := ∑ i, (t i)ᴴ * ρ * t i

theorem trace_push (t : f → Mat d) (ρ : Mat d) :
    (push t ρ).trace = (ρ * gram t).trace := by
  rw [push, gram, Finset.mul_sum, trace_sum, trace_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]

theorem gram_scale (t : f → Mat d) (s : ℝ) :
    gram (fun i => s • t i) = s^2 • gram t := by
  simp only [gram, conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, ← sq, Finset.smul_sum]

theorem push_scale (t : f → Mat d) (ρ : Mat d) (s : ℝ) :
    push (fun i => s • t i) ρ = s^2 • push t ρ := by
  simp only [push, conjTranspose_smul, star_trivial, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, ← sq, Finset.smul_sum]

variable [DecidableEq d]

structure Flow (K : k → f → Mat d) (ρ σ : Mat d) : Prop where
  preserve : ∑ i, gram (K i) = 1
  transport : ∑ i, push (K i) ρ = σ

def complete [DecidableEq f] (a : f) (t : f → Mat d) (s : ℝ) (R : d × d → Mat d) :
    Option (d × d) → f → Mat d
  | none, i => s • t i
  | some p, i => if i = a then R p else 0

theorem repair [DecidableEq f] (a : f) (t : f → Mat d) (ρ σ : Mat d)
    (hρ : ρ.trace = 1) (hs : σ.PosSemidef) (hσ : σ.trace = 1)
    (s : ℝ) (h₁ : (1 - s^2 • gram t).PosSemidef)
    (h₂ : (σ - s^2 • push t ρ).PosSemidef) :
    ∃ K : Option (d × d) → f → Mat d,
      Flow K ρ σ ∧ ∀ i, K none i = s • t i := by
  have hw : (ρ * (1 - s^2 • gram t)).trace = (σ - s^2 • push t ρ).trace := by
    rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, trace_sub, trace_sub, trace_smul,
      trace_smul, trace_push, hρ, hσ]
  obtain ⟨R,hr,hr'⟩ := fill ρ h₁ h₂ hs hσ hw
  refine ⟨complete a t s R, ⟨?_, ?_⟩, fun _ => rfl⟩
  · have h (p : d × d) : gram (complete a t s R (some p)) = R p * (R p)ᴴ := by
      unfold gram
      rw [Finset.sum_eq_single a]
      · simp [complete]
      · intro i _ hi
        simp [complete,hi]
      · simp
    rw [Fintype.sum_option]
    simp_rw [h]
    change gram (fun i => s • t i) + _ = _
    rw [gram_scale, hr, add_sub_cancel]
  · have h (p : d × d) : push (complete a t s R (some p)) ρ = (R p)ᴴ * ρ * R p := by
      unfold push
      rw [Finset.sum_eq_single a]
      · simp [complete]
      · intro i _ hi
        simp [complete,hi]
      · simp
    rw [Fintype.sum_option]
    simp_rw [h]
    change push (fun i => s • t i) ρ + _ = _
    rw [push_scale, hr', add_sub_cancel]

end Strip

end SquareBand
