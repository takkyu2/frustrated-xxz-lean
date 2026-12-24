module

public import J1J2.SquarePower

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace TorusFee

variable {L n : ℕ} {x y r g K : ℝ} {p : Site L} {ω : State}

open Real

inductive Slot where
  | constant | first | diagonal | axial | axialFirst | axialDiag
  deriving DecidableEq

open Slot

structure Shifts where
  i : ℕ
  j : ℕ
  k : ℕ
  l : ℕ

def shifts (s : Slot) (j : ℕ) : Shifts :=
  if j % 2 = 0 then
    match s with
    | .constant => ⟨j+2,j,j+2,j⟩
    | .first => ⟨j+2,j+2,j+2,j+2⟩
    | .diagonal => ⟨j+4,j,j+2,j+2⟩
    | .axial => ⟨j+2,j+2,j+2,j+2⟩
    | .axialFirst => ⟨j+4,j+4,j+4,j+4⟩
    | .axialDiag => ⟨j+4,j+2,j+4,j+2⟩
  else
    match s with
    | .constant => ⟨j+1,j+1,j+1,j+1⟩
    | .first => ⟨j+3,j+1,j+3,j+1⟩
    | .diagonal => ⟨j+3,j+1,j+3,j+1⟩
    | .axial => ⟨j+3,j+3,j+3,j+3⟩
    | .axialFirst => ⟨j+3,j+3,j+3,j+3⟩
    | .axialDiag => ⟨j+5,j+3,j+5,j+3⟩

def axialMass (j : ℕ) :=
  (coefficient (j+2)^2 + coefficient (j+3)^2)/2

def axialSide (j : ℕ) :=
  (coefficient (j+4)*coefficient (j+2) + coefficient (j+5)*coefficient (j+3))/2

def unit (s : Slot) (j : ℕ) : ℝ :=
  let q := shifts s j
  (wallis q.i * wallis q.j + wallis q.k * wallis q.l) / 4

theorem unit_eq (s : Slot) (j : ℕ) :
    unit s j = match s with
      | .constant => mass0 j
      | .first => mass0 (j+1)
      | .diagonal => mass2 j
      | .axial => axialMass j
      | .axialFirst => axialMass (j+1)
      | .axialDiag => axialSide j := by
  have hv (i : ℕ) : coefficient i = if i%2=0 then wallis i else 0 := by
    simp only [coefficient,Nat.even_iff]
  by_cases h : j%2=0
  · have h1 : (j+1)%2 ≠ 0 := by omega
    have h2 : (j+2)%2 = 0 := by omega
    have h3 : (j+3)%2 ≠ 0 := by omega
    have h4 : (j+4)%2 = 0 := by omega
    have h5 : (j+5)%2 ≠ 0 := by omega
    cases s <;> simp [unit,shifts,mass0,mass2,axialMass,axialSide,hv,h,h1,h2,h3,h4,h5] <;> ring
  have h1 : (j+1)%2 = 0 := by omega
  have h2 : (j+2)%2 ≠ 0 := by omega
  have h3 : (j+3)%2 = 0 := by omega
  have h4 : (j+4)%2 ≠ 0 := by omega
  have h5 : (j+5)%2 = 0 := by omega
  cases s <;> simp [unit,shifts,mass0,mass2,axialMass,axialSide,hv,h,h1,h2,h3,h4,h5] <;> ring

theorem indices (s : Slot) (j : ℕ) :
    let q := shifts s j
    j ≤ q.i ∧ q.i ≤ j+6 ∧ j ≤ q.j ∧ q.j ≤ j+6 ∧
    j ≤ q.k ∧ q.k ≤ j+6 ∧ j ≤ q.l ∧ q.l ≤ j+6 := by
  cases s <;> unfold shifts <;> split <;> dsimp <;> omega

theorem unit_range (s : Slot) (j : ℕ) :
    wallis (j+6)^2/2 ≤ unit s j ∧ unit s j ≤ wallis j^2/2 := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := indices s j
  have h (u v : ℕ) (hu : j ≤ u) (hu' : u ≤ j+6) (hv : j ≤ v) (hv' : v ≤ j+6) :
      wallis (j+6)^2 ≤ wallis u*wallis v ∧ wallis u*wallis v ≤ wallis j^2 := by
    rw [sq,sq]
    exact ⟨mul_le_mul (wallis_anti hu') (wallis_anti hv') (wallis_pos _).le (wallis_pos _).le,
      mul_le_mul (wallis_anti hu) (wallis_anti hv) (wallis_pos _).le (wallis_pos _).le⟩
  have ha := h _ _ h1 h2 h3 h4
  have hb := h _ _ h5 h6 h7 h8
  unfold unit
  constructor <;> linarith only [ha,hb]

end TorusFee
end FrustratedXXZ
