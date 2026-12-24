module

public import XXZ.CrownWeight

/-!
# Finite-size moment estimates and temperature limits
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


theorem excess_eq (t K h : ℝ) (hp : 0 < β) (L : ℕ) :
    excess t K h β L =
    Real.log (moment t K h β L / moment t K 0 β L) / (β * volume L) := by
  change Real.log (Heat.Z β (hamiltonian t K (2*K+h) L))/(β*volume L) -
    Real.log (Heat.Z β (hamiltonian t K (2*K) L))/(β*volume L) - h/2 = _
  rw [as_moment,moment_zero,Real.log_mul (moment_pos ..).ne' (Real.exp_pos _).ne',
    Real.log_exp,Real.log_div (moment_pos ..).ne' (moment_pos ..).ne']
  have hv := volume_pos L
  field_simp
  ring

theorem moment_iff (t K h r : ℝ) (hp : 0 < β) (L : ℕ) :
    excess t K h β L ≤ r ↔
      moment t K h β L ≤ Real.exp (β * volume L * r) * moment t K 0 β L := by
  have hv := volume_pos L
  rw [excess_eq t K h hp L,div_le_iff₀ (mul_pos hp hv),
    Real.log_le_iff_le_exp (div_pos (moment_pos ..) (moment_pos ..)),
    div_le_iff₀ (moment_pos ..),mul_comm r]

theorem estimate {N : ℕ} {b : ℝ} (hr : 0 < R) (ha : 0 < a)
    (hc : 0 < c) (hC : 0 < C)
    (hz : ∀ L, N ≤ L → 2*R ∣ L+3 → ∀ β : ℝ, b ≤ β → 0 < β →
      ∀ h : ℝ, |h| ≤ a →
      moment t K h β L ≤ Real.exp (β * volume L * (C*Real.exp (-(β*c)))) * moment t K 0 β L) :
    Estimate t K a c C R N b :=
  ⟨hr,ha,hc,hC,fun L hl hd β hb hp h hh =>
    (moment_iff _ _ _ _ hp _).mpr (hz L hl hd β hb hp h hh)⟩

end XY.Square.Crown
