module

public import XXZ.CrownHistory

/-!
# Staggering and the endpoint equalities in the two-color representation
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


variable (ho : 2 ∣ L+3)

def dye (ho : 2 ∣ L+3) (σ : Config (Site L)) : Config (Site L) :=
  fun x => if shade ho x = 0 then σ x else !σ x

@[simp] theorem dye_dye (σ : Config (Site L)) : dye ho (dye ho σ) = σ := by
  funext x
  unfold dye
  split <;> simp

@[simp] theorem dye_pair (e : Edge L) (σ : Config (Site L)) :
    dye ho σ e.1 = dye ho σ (tip e) ↔ e ∉ walls σ := by
  rw [mem_walls]
  unfold dye
  rw [shade_tip]
  exact (show ∀ (z : ZMod 2) (x y : Bool),
    (if z = 0 then x else !x) = (if z+1 = 0 then y else !y) ↔ x ≠ y by decide) _ _ _

@[simp] theorem dye_eq (σ τ : Config (Site L)) (x : Site L) :
    dye ho σ x = dye ho τ x ↔ σ x = τ x := by
  unfold dye
  split <;> simp

def Quiet (e : Edge L) (σ τ : Config (Site L)) : Prop :=
  ∀ x, ¬ incident e x → σ x = τ x

def Paired (l : Letter L) (σ τ : Config (Site L)) : Prop :=
  match l with
  | none => σ = τ
  | some (e,b) => σ e.1 = σ (tip e) ∧ τ e.1 = τ (tip e) ∧
      (if b then Quiet e σ τ else σ = τ)

theorem switch_ok (he : e ∉ walls σ) :
    e ∉ walls (switch e σ) ∧ Quiet e σ (switch e σ) := by
  constructor
  · rw [mem_walls]
    simp only [switch,Function.comp_apply,Equiv.swap_apply_left,Equiv.swap_apply_right]
    exact Ne.symm (mt (mem_walls _).mpr he)
  intro x hx
  rw [switch_at he]
  simp [hx]

theorem quiet_options (he : e ∉ walls σ) (hf : e ∉ walls τ) (hq : Quiet e σ τ) :
    σ = τ ∨ switch e σ = τ := by
  rw [mem_walls] at he hf
  by_cases h : σ e.1 = τ e.1
  · left
    funext x
    by_cases hi : incident e x
    · rcases hi with rfl|rfl
      · exact h
      · exact (show ∀ a b c d : Bool, a ≠ b → c ≠ d → a = c → b = d by decide)
          _ _ _ _ he hf h
    exact hq x hi
  right
  funext x
  by_cases hi : incident e x
  · rcases hi with rfl|rfl
    · simp only [switch,Function.comp_apply,Equiv.swap_apply_left]
      exact (show ∀ a b c : Bool, a ≠ b → a ≠ c → b = c by decide) _ _ _ he h
    · simp only [switch,Function.comp_apply,Equiv.swap_apply_right]
      exact (show ∀ a b c : Bool, b ≠ c → a ≠ b → a = c by decide) _ _ _ hf h
  rw [switch_at ((mem_walls e).not.mpr he),ite_eq_right hi]
  exact hq x hi

end XY.Square.Crown
