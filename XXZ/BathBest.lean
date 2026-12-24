module

public import XXZ.BathAlong

/-!
# Two successive maxima on the full extended sphere
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bath

open Finset Matrix Mirror

variable {X I : Type} [Fintype X] [Fintype I] {L : ℕ}
  {ψ : Wave X} {u v w a c r s t K α β : ℝ} {i j : X} {B : Frame}
variable {a b : Bool} {x y : Site L} {φ : Wave (Node L)}

def value (B : Frame) (f : Bool) (φ : Wave (Node L)) :=
  ∑ b : Bool, ∑ x : Site L, evaluate B f φ b x

theorem value_change (h : Even (L+3)) (B : Frame) (f : Bool) (φ : Wave (Node L))
    (a : Bool) (y : Site L) :
    let d := splitGrid h a y
    ∑ b : Bool, ∑ x : Site L, change h B f φ a y b x =
      2*(value B f (d.front φ) + value B f (d.back φ) - 2*value B f φ) := by
  simp only [change,value,sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,opposite_sum]
  ring

theorem value_cont (B : Frame) (f : Bool) :
    Continuous (fun φ : Wave (Node L) => value B f φ) := by
  have he := @continuous_ev (Node L) inferInstance
  cases f <;> simp only [value,evaluate,rate,score,base,graft,due,obs,point,
    Bool.false_eq_true,ite_false,ite_true] <;> fun_prop

theorem choose (B : Frame) (L : ℕ) :
    ∃ φ : Wave (Node L), mass φ = 1 ∧
      (∀ ξ : Wave (Node L), mass ξ = 1 → value B true ξ ≤ value B true φ) ∧
      ∀ ξ : Wave (Node L), mass ξ = 1 → value B true ξ = value B true φ → value B false ξ ≤ value B false φ := by
  obtain ⟨φ,hφ,hmax⟩ := (unit_compact (Node L)).exists_isMaxOn (unit_nonempty _)
    (value_cont B true).continuousOn
  let S := {ξ : Wave (Node L) | value B true ξ = value B true φ}
  have hs : IsClosed S := isClosed_eq (value_cont B true) continuous_const
  obtain ⟨ψ,⟨hψ,he⟩,hb⟩ := ((unit_compact _).inter_right hs).exists_isMaxOn
    ⟨φ,hφ,rfl⟩ (value_cont B false).continuousOn
  change value B true ψ = value B true φ at he
  exact ⟨ψ,hψ,fun _ hx => (hmax hx).trans he.ge,fun _ hx hu => hb ⟨hx,hu.trans he⟩⟩

end XY.Square.Bath
