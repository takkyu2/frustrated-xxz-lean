module

public import XXZ.Sheet.Strip.Window
public import XXZ.Sheet.Bath.Rayleigh

/-!
# Open-strip variational comparison

The constants accounting for the open ends need only be finite.
Escape to infinite length takes place after the operator data have been
fixed. A Rayleigh estimate suffices for the discarded trajectories.
-/
@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate

namespace SquareBand

namespace Strip

open Matrix Finset
open scoped MatrixOrder

variable {d f k r : Type} [Fintype d] [DecidableEq d] [Fintype f] [Fintype k]
variable {ρ σ : Mat d}

theorem Protected.upper {K : k → f → Mat d} {m : k} {a : ℝ}
    (h : Protected K ρ σ m a) (hρ : ρ.PosSemidef) (hr : ρ.trace = 1) (hs : σ.trace = 1)
    {A : Mat f} {c : ℝ} (hc : 0 ≤ c) (ha : Bath.Rayleigh (-A) (-c))
    {t : f → Mat d} {s : ℝ} (hm : ∀ i, K m i = s • t i) :
    (state K ρ * A).trace ≤ s^2 * (density t ρ * A).trace + c * (1 - a) := by
  have h₁ := ha.density (remainder_positive K hρ m)
  have h₂ := h.probability hρ
  rw [hr, mul_one, ← density_trace] at h₂
  rw [trace_sub, h.toFlow.state_trace, hs, Matrix.neg_mul, trace_neg, trace_mul_comm,
    Matrix.sub_mul, trace_sub] at h₁
  rw [funext hm, density_scale, Matrix.smul_mul, trace_smul, smul_eq_mul, trace_smul, smul_eq_mul] at h₁
  rw [funext hm, density_scale, trace_smul, smul_eq_mul] at h₂
  linarith [mul_le_mul_of_nonneg_left h₂ hc]

theorem Protected.trial {K : k → f → Mat d} {m : k} {a : ℝ}
    (h : Protected K ρ ρ m a) (hρ : ρ.PosSemidef) (hr : ρ.trace = 1)
    {t : f → Mat d} {s : ℝ} (hm : ∀ i, K m i = s • t i)
    (n : ℕ) {A : Mat (Fin n → f)} {c : ℝ} (hc : 0 ≤ c) (ha : Bath.Rayleigh (-A) (-c)) :
    (state (Strip.chain K n) ρ * A).trace ≤
      (s^n)^2 * (density (run t n) ρ * A).trace + c * (1 - a^n) :=
  (h.chain n).upper hρ hr hr hc ha (chain_mark hm n)

end Strip

end SquareBand
