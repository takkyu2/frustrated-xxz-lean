module

public import J1J2.Plaquette

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Mirror Matrix

variable {L : ℕ} {t K : ℝ}

abbrev shift (L : ℕ) (a : Bool) := project L (step a)

theorem near_tangent (a : Bool) (u x : Site L) :
    near a u (x + shift L (!a)) ↔ near a u x := by
  cases a <;> simp [near,shiftAxis,shift,project,step]

theorem flip_tangent (a : Bool) (u x : Site L) :
    flip a u (x + shift L (!a)) = flip a u x + shift L (!a) := by
  rw [flip_step,ite_eq_right (by cases a <;> decide)]

theorem face_ne (x : Site L) (a : Bool) :
    x ≠ x + shift L a + shift L (!a) ∧ x + shift L (!a) ≠ x + shift L a := by
  have hn := neighbor_ne L x a
  cases a <;> simp [shift,step,project,add_assoc] at hn ⊢ <;> tauto

theorem same_side (h : Even (L+3)) (a : Bool) (u : Site L)
    (t K : ℝ) (ψ : Wave (Site L)) {x y : Site L} (hn : x ≠ y)
    (he : near a u x ↔ near a u y) :
    changePair (line h a u) (bare t K) ψ (flip a u) x y = 0 := by
  let d := line h a u
  have hr (i) : flip a u (d.l i) = d.r i := rfl
  by_cases hx : near a u x
  · let i : {z // near a u z} := ⟨x,hx⟩
    let j : {z // near a u z} := ⟨y,he.mp hx⟩
    have hij : i ≠ j := fun e => hn (congrArg Subtype.val e)
    exact (along 1 d _ hr (flip_sq _ _) t K ψ hij).2.1
  · let i : {z // near a u z} := ⟨flip a u x,(near_flip h a u _).mpr hx⟩
    let j : {z // near a u z} := ⟨flip a u y,(near_flip h a u _).mpr (mt he.mpr hx)⟩
    have hi : d.r i = x := flip_sq _ _ x
    have hj : d.r j = y := flip_sq _ _ y
    have hij : i ≠ j := fun e => hn (hi.symm.trans ((congrArg d.r e).trans hj))
    have ht := (along 1 d _ hr (flip_sq _ _) t K ψ hij).2.2.2
    rwa [hi,hj] at ht

/-- Reflecting a plaquette across one axis leaves the two tangent axial bonds unchanged,
so their paired contributions cancel separately. -/
theorem square_change (h : Even (L+3)) (a : Bool) (u x : Site L)
    (ht : 0 ≤ t) (hk : 0 ≤ K) (ψ : Wave (Site L)) :
    let d := line h a u
    let p := shift L a
    let q := shift L (!a)
    let r := flip a u
    changePair d (bare t K) ψ r x (x+p) +
    changePair d (bare t K) ψ r (x+q) (x+p+q) +
    changePair d (bare (-t) K) ψ r x (x+p+q) +
    changePair d (bare (-t) K) ψ r (x+q) (x+p) ≤ 0 := by
  let d := line h a u
  let p := shift L a
  let q := shift L (!a)
  let r := flip a u
  have hr (i) : r (d.l i) = d.r i := rfl
  have hx := near_tangent a u x
  have hy := near_tangent a u (x+p)
  dsimp only
  by_cases he : near a u x ↔ near a u (x+p)
  · have hv : x+q ≠ x+p+q := fun e => neighbor_ne L x a (add_right_cancel e)
    rw [same_side h a u _ _ ψ (neighbor_ne L x a) he,
      same_side h a u _ _ ψ hv (hx.trans (he.trans hy.symm)),
      same_side h a u _ _ ψ (face_ne x a).1 (he.trans hy.symm),
      same_side h a u _ _ ψ (face_ne x a).2 (hx.trans he)]
    norm_num
  have h1 : flip a u x = x + shift L a := flip_cross h a a u x he
  have h2 : flip a u (x + shift L (!a)) = x + shift L a + shift L (!a) := by
    rw [flip_tangent,h1]
  rw [← h2,← h1]
  by_cases hn : near a u x
  · exact face_compare d r hr (flip_sq a u) ht hk ψ ⟨x,hn⟩ ⟨x+q,hx.mpr hn⟩ x (x+q)
      (Or.inl ⟨rfl,rfl⟩)
  · exact face_compare d r hr (flip_sq a u) ht hk ψ
      ⟨r x,(near_flip h a u x).mpr hn⟩
      ⟨r (x+q),(near_flip h a u (x+q)).mpr (mt hx.mp hn)⟩ x (x+q)
      (Or.inr ⟨(flip_sq a u x).symm,(flip_sq a u (x+q)).symm⟩)

end FrustratedXXZ
