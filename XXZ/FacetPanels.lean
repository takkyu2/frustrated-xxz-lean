module

public import XXZ.FacetLayout

/-!
# Pairing a local event at a block with the event at its reflected block
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Facet

open Finset Matrix NormedSpace Mirror Crown
open scoped Matrix.Norms.Operator

variable {t K h β a c C ρ : ℝ} {L R : ℕ}

variable {N : ℕ} [NeZero N]

namespace Layout

variable (p : Layout L N)

def Respect (T : (p.Inner → Bool) → Prop) (w : p.Inner → p.Inner) :=
  ∀ f, T (f ∘ w) ↔ T f

structure Symmetric (T : (p.Inner → Bool) → Prop) : Prop where
  row : p.Respect T p.warpx
  column : p.Respect T p.warpy
  time : p.Respect T p.warpt

theorem align {V : Type} [Fintype V] (q : Face p.Blocks) (e : V × V ≃ Film L N)
    (hw : split e (cycle t K β)) (T : (p.Inner → Bool) → Prop) (w : p.Inner → p.Inner)
    (hr : p.Respect T w)
    (hp : ∀ (i : q.Half) (x y : V) (j : p.Inner),
        p.view i.val (e (x,y)) j = p.view i.val (e (x,x)) j ∧
        p.view (q.rev i.val) (e (x,y)) (w j) = p.view i.val (e (y,y)) j)
    (s : ℝ) : Balanced q (score (cycle t K β) (wager s (p.hit T))) := by
  refine wagers_balance q e hw _ (fun i x => p.hit T i.val (e (x,x))) ?_ s
  intro i x y
  unfold hit
  constructor
  · rw [show p.view i.val (e (x,y)) = _ from funext fun j => (hp i x y j).1]
  rw [← hr (p.view (q.rev i.val) (e (x,y))),
    show p.view (q.rev i.val) (e (x,y)) ∘ w = _ from funext fun j => (hp i x y j).2]

theorem align_space (q : Face p.Blocks) (a : Bool) (z : Site L)
    (T : (p.Inner → Bool) → Prop) (w : p.Inner → p.Inner) (hr : p.Respect T w)
    (hp : ∀ (i : q.Half) (j : p.Inner), near a z (p.pos i.val j).2 ∧
       p.pos (q.rev i.val) (w j) = ((p.pos i.val j).1,Mirror.flip a z (p.pos i.val j).2))
    (ht : 0 ≤ t) (hk : 0 ≤ K) (hb : 0 ≤ β) (s : ℝ) :
    Balanced q (score (cycle t K β) (wager s (p.hit T))) := by
  apply p.align q _ (cycle_space p.even a z ht hk hb) T w hr _ s
  intro i x y j
  have H := fun u v => space_bits p.parity p.even a z u v (p.pos i.val j).1
    (p.pos i.val j).2 (hp i j).1
  unfold view
  rw [(hp i j).2]
  exact ⟨(H x y).1.trans (H x x).1.symm,(H x y).2.trans (H y y).1.symm⟩

end Layout

end XY.Square.Facet
