module

public import XXZ.CrownMesh

/-!
# Endpoint constraints for a single horizontal record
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


def Allowed (l : Letter L) (σ τ : Config (Site L)) : Prop :=
  match l with
  | none => σ = τ
  | some m => m.1 ∉ walls σ ∧ (σ = τ ∨ (m.2 = true ∧ switch m.1 σ = τ))

theorem switch_diff (he : e ∉ walls σ) : switch e σ ≠ σ := by
  intro h
  have h₁ := congrFun h e.1
  change σ (Equiv.swap e.1 (tip e) e.1) = σ e.1 at h₁
  rw [Equiv.swap_apply_left] at h₁
  exact he ((mem_walls e).mpr h₁.symm)

theorem local_eq (l : Letter L) (σ τ : Config (Site L)) :
    localOp l σ τ = if Allowed l σ τ then 1 else 0 := by
  cases l with
  | none => by_cases h : σ = τ <;> simp [h,localOp,Allowed,Matrix.one_apply]
  | some m =>
    obtain ⟨e,b⟩ := m
    by_cases h : e ∈ walls σ
    · cases b <;> simp [-mem_walls,localOp,stamp,direct,diagonal_apply,Walls.rotate,Allowed,h]
    by_cases hs : σ = τ
    · subst τ
      cases b <;> simp [-mem_walls,localOp,stamp,direct,Walls.rotate,Allowed,h,switch_diff h]
    cases b <;> simp [-mem_walls,localOp,stamp,direct,hs,Walls.rotate,Allowed,h]

theorem particle_eq {l : Letter L} (ha : Allowed l σ τ) : particle σ = particle τ := by
  cases l with
  | none => rw [show σ = τ from ha]
  | some m =>
    rcases ha.2 with rfl | ⟨_,rfl⟩
    · rfl
    simp only [particle,counts]

theorem mesh_entry (t K δ : ℝ) (σ τ : Config (Site L)) :
    mesh t K δ L σ τ = ∑ l : Letter L, if Allowed l σ τ then (mass t K δ l:ℂ) else 0 := by
  simp only [mesh,Matrix.sum_apply,Matrix.smul_apply,local_eq,smul_eq_mul,mul_ite,mul_one,
    mul_zero]

end XY.Square.Crown
