module

public import XXZ.RotorRotate

/-!
# Two trial lines for the pressure, uniform over the full anisotropy axis
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.RotorBox

open Finset Matrix

variable {X : Type} [Fintype X] {L : ℕ} {t K x y z : ℝ} {ψ : Wave (Site L)}

theorem plane (t K c s : ℝ) (hc : 0 ≤ c) (hu : c^2+s^2 = 1) :
    K/2 + t*c^6 + (t+K/2)*(s*c^3) ≤ pressure t K (2*K) := by
  obtain ⟨r,hc',hs'⟩ := rotor_exists hc hu
  have h (L : ℕ) (ho : 2 ∣ L+3) :
      ∃ ψ : Wave (Site L), Sample ψ (c^6) (-s*c^3) (-s*c^3) := by
    obtain ⟨ψ,hψ⟩ := rotor r ho
    rw [hc',hs'] at hψ
    exact planes hψ
  linarith only [comparison t K h]

theorem axis (t K c s : ℝ) (hc : 0 ≤ c) (hu : c^2+s^2 = 1) :
    K/2 + K/2*c^6 + 2*t*(s*c^3) ≤ pressure t K (2*K) := by
  obtain ⟨r,hc',hs'⟩ := rotor_exists (s := -s) hc (by rw [neg_sq,hu])
  have h (L : ℕ) (ho : 2 ∣ L+3) :
      ∃ ψ : Wave (Site L), Sample ψ (s*c^3) (-(s*c^3)) (-(c^6)) := by
    obtain ⟨ψ,hψ⟩ := rotor r ho
    rw [hc',hs',neg_neg] at hψ
    exact sublattice hψ ho
  linarith only [comparison t K h]

end XY.Square.RotorBox
