module

public import J1J2.FullBridge

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Mirror Matrix
namespace Sharp

variable {L : ℕ} {t K : ℝ}

theorem inside (h : Even (L+3)) (a : Bool) (u : Site L)
    (t K s : ℝ) (ψ : Wave (Site L)) {x y : Site L} (hn : x ≠ y)
    (he : near a u x ↔ near a u y) :
    changePair (line h a u) (adjusted t K s) ψ (flip a u) x y = 0 := by
  let d := line h a u
  have hr (i) : flip a u (d.l i) = d.r i := rfl
  by_cases hx : near a u x
  · let i : {z // near a u z} := ⟨x,hx⟩
    let j : {z // near a u z} := ⟨y,he.mp hx⟩
    have hij : i ≠ j := fun e => hn (congrArg Subtype.val e)
    exact (on_side d _ hr (flip_sq _ _) t K s ψ hij).1
  · let i : {z // near a u z} := ⟨flip a u x,(near_flip h a u _).mpr hx⟩
    let j : {z // near a u z} := ⟨flip a u y,(near_flip h a u _).mpr (mt he.mpr hx)⟩
    have hi : d.r i = x := flip_sq _ _ x
    have hj : d.r j = y := flip_sq _ _ y
    have hij : i ≠ j := fun e => hn (hi.symm.trans ((congrArg d.r e).trans hj))
    have ht := (on_side d _ hr (flip_sq _ _) t K s ψ hij).2
    rwa [hi,hj] at ht

/-- Reflecting a plaquette across one axis leaves the two tangent axial bonds unchanged,
so their paired contributions cancel separately. -/
theorem boundary (h : Even (L+3)) (a : Bool) (u x : Site L)
    (ht : 0 ≤ t) (hk : 0 ≤ K) (ψ : Wave (Site L)) (hm : mass ψ = 1) :
    let d := line h a u
    let p := shift L a
    let q := shift L (!a)
    let r := flip a u
    changePair d (adjusted t K 1) ψ r x (x+p) +
    changePair d (adjusted t K 1) ψ r (x+q) (x+p+q) +
    changePair d (adjusted (-t) K (-1)) ψ r x (x+p+q) +
    changePair d (adjusted (-t) K (-1)) ψ r (x+q) (x+p) ≤ 0 := by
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
    rw [inside h a u _ _ _ ψ (neighbor_ne L x a) he,
      inside h a u _ _ _ ψ hv (hx.trans (he.trans hy.symm)),
      inside h a u _ _ _ ψ (face_ne x a).1 (he.trans hy.symm),
      inside h a u _ _ _ ψ (face_ne x a).2 (hx.trans he)]
    norm_num
  have h1 : flip a u x = x + shift L a := flip_cross h a a u x he
  have h2 : flip a u (x + shift L (!a)) = x + shift L a + shift L (!a) := by
    rw [flip_tangent,h1]
  rw [← h2,← h1]
  by_cases hn : near a u x
  · exact adjusted_face d r hr (flip_sq a u) ht hk ψ hm ⟨x,hn⟩ ⟨x+q,hx.mpr hn⟩ x (x+q)
      (Or.inl ⟨rfl,rfl⟩)
  · exact adjusted_face d r hr (flip_sq a u) ht hk ψ hm
      ⟨r x,(near_flip h a u x).mpr hn⟩
      ⟨r (x+q),(near_flip h a u (x+q)).mpr (mt hx.mp hn)⟩ x (x+q)
      (Or.inr ⟨(flip_sq a u x).symm,(flip_sq a u (x+q)).symm⟩)

theorem sum_adjusted (h : Even (L+3)) (a : Bool) (u : Site L)
    (t K : ℝ) (ψ : Wave (Site L)) :
    (∑ x, changePair (line h a u) (adjusted t K 1) ψ (Mirror.flip a u) x (x + shift L a)) =
    2 * change (line h a u) ψ (Mirror.total (adjusted t K 1)) := by
  have hh := sum_change h a u (adjusted t K 1) (adjusted_comm _ _ _) ψ
  have hv : (∑ x, changePair (line h a u) (adjusted t K 1) ψ (Mirror.flip a u)
      x (x + shift L (!a))) = 0 :=
    Finset.sum_eq_zero fun x _ =>
      inside h a u t K 1 ψ (neighbor_ne L x (!a)) (near_tangent a u x).symm
  dsimp only at hh
  rw [Fintype.sum_bool] at hh
  unfold shift at hv
  cases a
  · rw [Bool.not_false] at hv
    simpa only [shift,change,hv,zero_add] using hh
  · rw [Bool.not_true] at hv
    simpa only [shift,change,hv,add_zero] using hh

def jointCost (t K : ℝ) (ψ : Wave (Site L)) :=
  2 * Mirror.total (adjusted t K 1) ψ + diagonals (adjusted (-t) K (-1) ψ) false

theorem jointCost_decreases (h : Even (L+3)) (a : Bool) (u : Site L)
    (ht : 0 ≤ t) (hk : 0 ≤ K) (ψ : Wave (Site L)) (hm : mass ψ = 1) :
    change (line h a u) ψ (jointCost t K) ≤ 0 := by
  let d := line h a u
  let r := Mirror.flip a u
  let A := changePair d (adjusted t K 1) ψ r
  let B := changePair d (adjusted (-t) K (-1)) ψ r
  let p := shift L a
  let q := shift L (!a)
  let C (x : Site L) := A x (x+p)
  have hv : ∑ x, (C x + C (x+q) + (B x (x+p+q) + B (x+q) (x+p))) ≤ 0 := by
    apply Finset.sum_nonpos
    intro x _
    have hx : A x (x+p) + A (x+q) (x+p+q) + B x (x+p+q) + B (x+q) (x+p) ≤ 0 :=
      boundary h a u x ht hk ψ hm
    unfold C
    rw [add_right_comm x q p,← add_assoc]
    exact hx
  have he : ∑ x, C x = 2 * change d ψ (Mirror.total (adjusted t K 1)) :=
    sum_adjusted h a u t K ψ
  have hf : diagonals B a = 2 * change d ψ (fun φ => diagonals (adjusted (-t) K (-1) φ) false) :=
    sum_diagonal_change h a u _ (adjusted_comm _ _ _) ψ
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    show (∑ x, C (x+q)) = ∑ x,C x from Equiv.sum_comp (Equiv.addRight q) C] at hv
  change (∑ x, C x) + (∑ x, C x) + diagonals B a ≤ 0 at hv
  rw [he,hf] at hv
  unfold change at hv
  change change d ψ _ ≤ _
  unfold change jointCost
  linarith only [hv]

end Sharp
end FrustratedXXZ
