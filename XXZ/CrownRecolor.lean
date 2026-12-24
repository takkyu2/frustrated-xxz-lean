module

public import XXZ.CrownPass

/-!
# Identifying two marked bits costs at most a factor of two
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


variable {n : ℕ} [NeZero n] {u v : Story L n} {i j : Fin n}

abbrev Palette (u : Story L n) := {w : Film L n // Valid u w}

theorem palette_size (u : Story L n) : Fintype.card (Palette u) = 2^pieces u := by
  rw [← Fintype.card_congr (colors u)]
  simp [pieces,Nat.card_eq_fintype_card]

def merge (x y : Component u) (f : Component u → Bool) : Component u → Bool :=
  fun z => if z = x then f y else f z

theorem merge_join (x y : Component u) (f : Component u → Bool) :
    merge x y f x = merge x y f y := by
  by_cases h : y = x <;> simp [merge,h]

theorem merge_left {x y : Component u} {f g : Component u → Bool}
    (h : merge x y f = merge x y g) (hx : f x = g x) : f = g := by
  funext z
  by_cases hz : z = x
  · exact hz ▸ hx
  simpa [merge,hz] using congrFun h z

theorem recolor (u v : Story L n) (p q : Mark L n)
    (h : ∀ w, Valid u w → w p.1 p.2 = w q.1 q.2 → Valid v w) :
    pieces u ≤ pieces v + 1 := by
  let x := node u p.1 p.2
  let y := node u q.1 q.2
  let F : (Component u → Bool) → Palette v × Bool := fun f =>
    (⟨color u (merge x y f), h _ (valid_color u _) (merge_join x y f)⟩,f x)
  have hf : Function.Injective F := by
    intro f g he
    apply merge_left (x:=x) (y:=y) _ (congrArg Prod.snd he)
    apply (colors u).injective
    exact Subtype.ext (congrArg (fun z : Palette v × Bool => z.1.val) he)
  have hh := Fintype.card_le_of_injective F hf
  rw [Fintype.card_congr (colors u),Fintype.card_prod,palette_size,palette_size,
    Fintype.card_bool,← pow_succ] at hh
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh

end XY.Square.Crown
