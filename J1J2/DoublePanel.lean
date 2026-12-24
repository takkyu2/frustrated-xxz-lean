module

public import J1J2.DoubleChart
public import J1J2.DoubleTable

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ.Trial.Double

open XY XY.Square XY.Square.RotorBox Matrix Finset

variable {L : ℕ} (ho : 2 ∣ L+3)

theorem four_chess : Four (chess ho) := by
  intro x
  rw [← chess_degree ho x]
  trans ∑ _i ∈ incidentSet (chess ho) x, (1:ℕ)
  · simp
  rw [incidentSet,sum_filter]
  apply sum_congr rfl
  intro i _
  have ht := (chess ho).apart i i
  split_ifs <;> grind

theorem four_reverse : Four (reverse (chess ho)) := by
  intro x
  rw [← four_chess ho x]
  congr 1
  ext i
  simp [incidentSet,reverse,or_comm]

variable {l k : List (Wire 36)} {b c : Bool} {y : Fin 36} {z z' : ZMod 2}

theorem layout (h : Fits L) (x : Site L) (co : Cone l k 14 y)
    (hl : Pattern z b c l) (hk : Pattern z' b c k)
    (hz : shade ho x+z ≠ 0) (hz' : shade ho x+z' = 0) :
    Layout (chart h x b c) (reverse (chess ho)) (chess ho) l k 14 y :=
  ⟨co,front_live ho h x hz hl,back_live ho h x hz' hk,four_reverse ho,four_chess ho⟩

set_option maxRecDepth 5500
set_option maxHeartbeats 5000000

theorem across_cone : Cone across1 across2 14 20 := by
  constructor <;> decide +kernel

theorem across_front : ∀ a, Pattern 1 a false across1 := by
  unfold Pattern
  decide +kernel

theorem across_back : ∀ a, Pattern 0 a false across2 := by
  unfold Pattern
  decide +kernel

theorem across_layout (h : Fits L) (x : Site L) (a : Bool) (hx : shade ho x = 0) :
    Layout (chart h x a false) (reverse (chess ho)) (chess ho) across1 across2 14 20 := by
  apply layout ho h x across_cone (across_front a) (across_back a)
  · rw [hx]; decide
  rw [hx,add_zero]

theorem returning_cone : Cone returning1 returning2 14 20 := by
  constructor <;> decide +kernel

theorem returning_front : ∀ a, Pattern 0 a false returning1 := by
  unfold Pattern
  decide +kernel

theorem returning_back : ∀ a, Pattern 1 a false returning2 := by
  unfold Pattern
  decide +kernel

theorem returning_layout (h : Fits L) (x : Site L) (a : Bool) (hx : shade ho x ≠ 0) :
    Layout (chart h x a false) (reverse (chess ho)) (chess ho) returning1 returning2 14 20 := by
  apply layout ho h x returning_cone (returning_front a) (returning_back a)
  · rwa [add_zero]
  exact (show ∀ u : ZMod 2, u ≠ 0 → u + 1 = 0 by decide) _ hx

theorem bright_cone : Cone bright1 bright2 14 21 := by
  constructor <;> decide +kernel

theorem bright_front : ∀ a, Pattern 1 false a bright1 := by
  unfold Pattern
  decide +kernel

theorem bright_back : ∀ a, Pattern 0 false a bright2 := by
  unfold Pattern
  decide +kernel

theorem bright_layout (h : Fits L) (x : Site L) (a : Bool) (hx : shade ho x = 0) :
    Layout (chart h x false a) (reverse (chess ho)) (chess ho) bright1 bright2 14 21 := by
  apply layout ho h x bright_cone (bright_front a) (bright_back a)
  · rw [hx]; decide
  rw [hx,add_zero]

theorem dark_cone : Cone dark1 dark2 14 21 := by
  constructor <;> decide +kernel

theorem dark_front : ∀ a, Pattern 0 false a dark1 := by
  unfold Pattern
  decide +kernel

theorem dark_back : ∀ a, Pattern 1 false a dark2 := by
  unfold Pattern
  decide +kernel

theorem dark_layout (h : Fits L) (x : Site L) (a : Bool) (hx : shade ho x ≠ 0) :
    Layout (chart h x false a) (reverse (chess ho)) (chess ho) dark1 dark2 14 21 := by
  apply layout ho h x dark_cone (dark_front a) (dark_back a)
  · rwa [add_zero]
  exact (show ∀ u : ZMod 2, u ≠ 0 → u + 1 = 0 by decide) _ hx

end FrustratedXXZ.Trial.Double
