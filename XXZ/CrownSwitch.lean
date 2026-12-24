module

public import XXZ.CrownRecolor

/-!
# Changing one record without restricting the particle sector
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

theorem valid_replace (u v : Story L n) (w : Film L n) (i : Fin n)
    (h : ∀ j, j ≠ i → u j = v j) (hu : Valid u w)
    (hp : Paired (v i) (w i) (w (i+1))) : Valid v w := by
  intro j
  by_cases hj : j = i
  · subst j; exact hp
  rw [← h j hj]
  exact hu j

theorem join_pair (m : Record L) (σ : Config (Site L)) (he : σ m.1.1 = σ (tip m.1)) :
    Paired (some m) σ σ := by
  refine ⟨he,he,?_⟩
  cases m.2
  · exact rfl
  exact fun _ _ => rfl

theorem cut_pair {m : Record L} (h : Paired (some m) σ τ)
    (he : σ m.1.1 = τ m.1.1) : σ = τ := by
  rcases m with ⟨e,_|_⟩
  · exact h.2.2
  funext x
  by_cases hx : incident e x
  · rcases hx with rfl|rfl
    · exact he
    exact h.1.symm.trans (he.trans h.2.1)
  exact h.2.2 x hx

theorem add_one (hi : u i = none) {m : Record L} (hj : v i = some m)
    (he : ∀ j, j ≠ i → u j = v j) :
    pieces u ≤ pieces v + 1 ∧ pieces v ≤ pieces u + 1 := by
  constructor
  · apply recolor u v (i,m.1.1) (i,tip m.1)
    intro w hw h
    refine valid_replace u v w i he hw ?_
    have ha := hw i
    rw [hi] at ha
    rw [hj,← show w i = w (i+1) from ha]
    exact join_pair m _ h
  apply recolor v u (i,m.1.1) (i+1,m.1.1)
  intro w hw h
  refine valid_replace v u w i (fun j hj => (he j hj).symm) hw ?_
  have ha := hw i
  rw [hj] at ha
  rw [hi]
  exact cut_pair ha h

theorem fewer {m : Record L} (hi : u i = none) (hj : v i = some m)
    (hm : m.2 = false) (he : ∀ j, j ≠ i → u j = v j) : pieces v ≤ pieces u := by
  have h (w : Palette v) : Valid u w.1 := by
    refine valid_replace v u w.1 i (fun j hj => (he j hj).symm) w.2 ?_
    have ha := w.2 i
    rw [hj] at ha
    rw [hi]
    simpa only [hm,Bool.false_eq_true,ite_false,Paired] using ha.2.2
  have hcard := Fintype.card_le_of_injective (fun w : Palette v => (⟨w.1,h w⟩:Palette u))
    (fun a b hab => Subtype.ext (congrArg (fun w : Palette u => w.val) hab))
  rw [palette_size,palette_size] at hcard
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hcard

end XY.Square.Crown
