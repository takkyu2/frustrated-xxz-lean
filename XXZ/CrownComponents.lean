module

public import XXZ.CrownColors

/-!
# Components as common color classes and the exact spin multiplicity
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


variable {n : ℕ} [NeZero n]

abbrev Mark (L n : ℕ) := Fin n × Site L

def same (u : Story L n) : Setoid (Mark L n) where
  r p q := ∀ v : Film L n, Valid u v → v p.1 p.2 = v q.1 q.2
  iseqv := ⟨fun _ _ _ => rfl,fun h v hv => (h v hv).symm,
    fun h g v hv => (h v hv).trans (g v hv)⟩

abbrev Component (u : Story L n) := Quotient (same u)

def node (u : Story L n) (i : Fin n) (x : Site L) : Component u :=
  Quotient.mk (same u) (i,x)

theorem nodes (u : Story L n) {i j : Fin n} {x y : Site L} :
    node u i x = node u j y ↔ ∀ v, Valid u v → v i x = v j y :=
  Quotient.eq

def color (u : Story L n) (f : Component u → Bool) : Film L n :=
  fun i x => f (node u i x)

theorem valid_color (u : Story L n) (f : Component u → Bool) :
    Valid u (color u f) := by
  intro i
  have he (v : Film L n) (hv : Valid u v) := hv i
  have hs {i j : Fin n} {x y : Site L} (h : ∀ v, Valid u v → v i x = v j y) :
      color u f i x = color u f j y := congrArg f ((nodes u).mpr h)
  cases h : u i with
  | none =>
    simp only [h,Paired] at he
    exact funext fun x => hs fun v hv => congrFun (he v hv) x
  | some m =>
    obtain ⟨e,b⟩ := m
    simp only [h,Paired] at he
    refine ⟨hs fun v hv => (he v hv).1,hs fun v hv => (he v hv).2.1,?_⟩
    cases b
    · exact funext fun x => hs fun v hv => congrFun (he v hv).2.2 x
    exact fun x hx => hs fun v hv => (he v hv).2.2 x hx

def colors (u : Story L n) : (Component u → Bool) ≃ {v : Film L n // Valid u v} where
  toFun f := ⟨color u f,valid_color u f⟩
  invFun v := Quotient.lift (fun p : Mark L n => v.1 p.1 p.2)
    (fun _ _ h => h v.1 v.2)
  left_inv f := funext fun p => Quotient.inductionOn p fun _ => rfl
  right_inv v := by rfl

def pieces (u : Story L n) := Nat.card (Component u)

end XY.Square.Crown
