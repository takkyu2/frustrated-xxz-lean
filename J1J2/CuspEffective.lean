module

public import J1J2.CuspLinear

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix Finset

namespace CuspBound

open Cusp Time Expansion Selection Pulse.Iso Neel
open scoped ComplexOrder

variable {η : State} {i j k : Cell} {b d : Bool} {y z : ℝ}
variable {s : Series (1/2) 1 (2*1) η}

def budget (n : ℕ) := (1/2:ℝ)^(15+41*n)

theorem decreasing : Antitone budget := by
  intro m n h
  exact pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    (by omega : 15+41*m ≤ 15+41*n)

theorem debit (n : ℕ) : (1/2:ℝ)^40 * budget n = 2*budget (n+1) := by
  unfold budget
  rw [← pow_add,show 15+41*(n+1) = 40+(15+41*n)+1 by omega,pow_succ _ (40+_)]
  ring

theorem lower_bonus (h : Top (1/2) η) (hr : 81/10000 ≤ radiusSq) :
    (1/2:ℝ)^15144 ≤ Cusp.bonus η := by
  obtain ⟨s,hs⟩ := source h
  apply transport h hr budget (by norm_num [budget]) decreasing
  intro n hn j b hj he
  have ht := (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (1/2:ℝ)^40)).trans
    (propagation hs h.1.1.1 hj b)
  rw [debit] at ht
  have he' : (1/2:ℝ)^16385 ≤ budget (n+1) := pow_le_pow_of_le_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (by omega : 15+41*(n+1) ≤ 16385)
  generalize (1/2:ℝ)^16385 = E at ht he'
  linarith only [ht,he']

theorem zero (hr : 81/10000 ≤ radiusSq) :
    (1/2:ℝ)^15144 ≤ FrustratedXXZ.jump 0 := by
  obtain ⟨ξ,hξ⟩ := top_exists (1/2)
  rw [identifies hξ hr]
  exact lower_bonus hξ hr

/-- The anisotropy derivative jump satisfies a uniform explicit lower bound on an existential positive interval in g. -/
theorem effective (hr : 81/10000 ≤ radiusSq) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1/4 ∧ ∀ g, 0 ≤ g → g ≤ c →
      (1/2:ℝ)^15145 ≤ FrustratedXXZ.jump g := by
  rw [show 15145 = 15144+1 by rfl,pow_succ,← div_eq_mul_one_div]
  exact uniform_of_bonus hr fun _ h => lower_bonus h hr


end CuspBound
end FrustratedXXZ
