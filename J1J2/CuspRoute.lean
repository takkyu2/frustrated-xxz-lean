module

public import J1J2.CuspAverage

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

theorem first {x : Cell} (hx : steps x = 1) :
    ∃ b : Bool, x = step b ∨ -x = step b := by
  obtain ⟨a,b⟩ := x
  simp only [steps] at hx
  rw [Bool.exists_bool]
  simp [step,Prod.ext_iff]
  omega

theorem predecessor {x : Cell} (hx : 1 < steps x) :
    ∃ (j : Cell) (b : Bool), 0 ≠ j ∧ steps j+1 = steps x ∧
      (x = j + step b ∨ -x = j + step b) := by
  suffices ∃ (j : Cell) (b : Bool), steps j+1 = steps x ∧
      (x = j + step b ∨ -x = j + step b) by
    obtain ⟨j,b,hj,he⟩ := this
    exact ⟨j,b,by rintro rfl; rw [show steps 0 = 0 by rfl] at hj; omega,hj,he⟩
  obtain ⟨a,b⟩ := x
  simp only [steps] at hx
  rcases lt_trichotomy a 0 with ha|ha|ha
  · exact ⟨(-a-1,-b),false,by simp [steps]; omega,Or.inr (by simp [step])⟩
  · subst a
    by_cases hb : 0 < b
    · exact ⟨(0,b-1),true,by simp [steps]; omega,Or.inl (by simp [step])⟩
    exact ⟨(0,-b-1),true,by simp [steps]; omega,Or.inr (by simp [step])⟩
  exact ⟨(a-1,b),false,by simp [steps]; omega,Or.inl (by simp [step])⟩

theorem one_edge (s : Series (1/2) 1 (2*1) η) (h : TI η) {x : Cell}
    (hx : steps x = 1) : signal η x ≤ Cusp.bonus η := by
  obtain ⟨b,hb⟩ := first hx
  have he : signal η x = signal η (step b) := by
    rcases hb with h'|h'
    · rw [h']
    rw [← even h x,h']
  rw [he,signal,← reverse_duo h.1 (step_ne b)]
  exact single_le_sum (f:=fun a => (η [(0,false),(step a,false)]).re)
    (fun a _ => (Complex.nonneg_iff.mp (word_pos s (duo 0 (step a) false))).1)
    (mem_univ b)

end CuspBound
end FrustratedXXZ
