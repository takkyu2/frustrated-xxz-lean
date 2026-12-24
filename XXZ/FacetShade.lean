module

public import XXZ.FacetSlot

/-!
# Staggered bits under the two spatial reflections
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Facet

open Finset Matrix NormedSpace Mirror
open scoped Matrix.Norms.Operator

variable {t K h β a c C ρ : ℝ} {L R : ℕ}

variable {X I : Type} [Fintype X] [Fintype I] {d : Cut X I} {A B F G : Op X} {P Q : Op I}

open Crown

theorem shade_flip (ho : 2 ∣ L+3) (a : Bool) (z x : Site L) :
    shade ho (Mirror.flip a z x) = shade ho x + 1 := by
  let g := ZMod.castHom ho (ZMod 2)
  have hc (s t : Coord L) : g (s + ref (t-s)) = g t + 1 := by
    simp only [ref,map_add,map_sub,map_neg,map_one]
    exact (show ∀ p q : ZMod 2, p + (-1 - (q-p)) = q + 1 by decide) _ _
  change g (_ + _) = g (x.1+x.2) + 1
  cases a <;> simp only [Mirror.flip,ite_true,Bool.false_eq_true,ite_false]
  · rw [map_add,hc,map_add]; abel
  rw [map_add,hc,map_add]; abel

def localBit (ho : 2 ∣ L+3) (x : Site L) (b : Bool) :=
  if shade ho x = 0 then b else !b

theorem localBit_flip (ho : 2 ∣ L+3) (a : Bool) (z x : Site L) (b : Bool) :
    localBit ho (Mirror.flip a z x) (!b) = localBit ho x b := by
  rw [localBit,localBit,shade_flip]
  exact (show ∀ (i : ZMod 2) (c : Bool), (if i + 1 = 0 then !c else !(!c)) =
    if i = 0 then c else !c by decide) _ _

variable {m : ℕ}

theorem space_bits (ho : 2 ∣ L+3) (h : Even (L+3)) (a : Bool) (z : Site L)
    (u v : Stripe {x // near a z x} m) (i : Fin m) (x : Site L) (hx : near a z x) :
    let w := halfSpace (Mirror.line h a z) m (u,v)
    dye ho (w i) x = localBit ho x (u i ⟨x,hx⟩) ∧
    dye ho (w i) (Mirror.flip a z x) = localBit ho x (v i ⟨x,hx⟩) := by
  let d := Mirror.line h a z
  let j : {x // near a z x} := ⟨x,hx⟩
  change localBit ho x (d.join (u i,v i) (d.l j)) = localBit ho x (u i j) ∧
    localBit ho (Mirror.flip a z x) (d.join (u i,v i) (d.r j)) = localBit ho x (v i j)
  rw [Cut.join_l,Cut.join_r,localBit_flip]
  exact ⟨rfl,rfl⟩

end XY.Square.Facet
