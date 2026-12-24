module

public import XXZ.FacetPanels

/-!
# A chessboard bound for arbitrary reflection-invariant tests of staggered spins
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

theorem compatible (T : (p.Inner → Bool) → Prop) (hT : p.Symmetric T)
    (ht : 0 < t) (hk : 2*t < K) (hb : 0 ≤ β) (s : ℝ) :
    Tiles p.t.even p.x.even p.y.even (score (cycle t K β) (wager s (p.hit T))) := by
  refine ⟨fun u => ?_,fun u => ?_,fun u => ?_⟩
  · let d := p.t.full u
    have hr : Reverses d := reverses p.t.even_N (p.t.atCut u)
    apply p.align (p.temporal u) _ (cycle_time hr ht hk hb) T _ hT.time _ s
    intro i x y j
    have hn : d.left (p.pos i.val j).1 := (p.t.inside u i.val.1 j.1).mpr i.property
    have he : p.pos ((p.temporal u).rev i.val) (p.warpt j) =
        (d.rev (p.pos i.val j).1,(p.pos i.val j).2) :=
      Prod.ext (p.t.outside u i.val.1 j.1).symm rfl
    unfold view
    rw [he]
    simp only [d.get_left hn,d.cross_left hn,and_self]
  · apply p.align_space (p.horiz u) false (p.x.atCut u,0) T _ hT.row _ ht.le (by linarith) hb s
    intro i j
    exact ⟨(p.x.inside u i.val.2.1 j.2.1).mpr i.property,
      Prod.ext rfl (Prod.ext (p.x.outside u i.val.2.1 j.2.1).symm rfl)⟩
  · apply p.align_space (p.vert u) true (0,p.y.atCut u) T _ hT.column _ ht.le (by linarith) hb s
    intro i j
    exact ⟨(p.y.inside u i.val.2.2 j.2.2).mpr i.property,
      Prod.ext rfl (Prod.ext rfl (p.y.outside u i.val.2.2 j.2.2).symm)⟩

theorem joint {s : ℝ} (T : (p.Inner → Bool) → Prop) (hT : p.Symmetric T)
    (ht : 0 < t) (hk : 2*t < K) (hb : 0 ≤ β)
    (hall : event (cycle t K β) (fun v => ∀ i, p.hit T i v) ≤
      Crown.moment t K 0 (N*β) L * Real.exp (-(s*Fintype.card p.Blocks))) (A : Finset p.Blocks) :
    event (cycle t K β) (fun v => ∀ i ∈ A, p.hit T i v) ≤
      Crown.moment t K 0 (N*β) L * Real.exp (-(s*A.card)) := by
  rw [← cycle_sum ht hk hb] at hall ⊢
  exact chess (p.compatible T hT ht hk hb s) hall A

end Layout

end XY.Square.Facet
