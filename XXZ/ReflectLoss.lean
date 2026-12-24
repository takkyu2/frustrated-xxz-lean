module

public import XXZ.MirrorCost
public import XXZ.MirrorLine

/-!
# Pairwise control of bond costs under torus reflection
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Mirror


variable {X I : Type} [Fintype X] [Fintype I] {L : ℕ} {t K : ℝ}

def loss (d : Cut X I) (F : Wave X → X → X → ℝ) (ψ : Wave X) (x y : X) :=
  F (d.first ψ) x y + F (d.second ψ) x y - 2 * F ψ x y

def changePair (d : Cut X I) (F : Wave X → X → X → ℝ) (ψ : Wave X) (r : X → X) (x y : X) :=
  loss d F ψ x y + loss d F ψ (r x) (r y)

theorem across {z : ℂ} (hz : z * conj z = 1) (d : Cut X I) (r : X → X) (hr : ∀ i, r (d.l i) = d.r i)
    (hl : Function.Involutive r) (ht : 0 ≤ t) (hk : 0 ≤ K)
    (ψ : Wave X) (hm : mass ψ = 1) (x : X) :
    changePair d (cost z t K) ψ r x (r x) ≤ 0 ∧
    changePair d (bare t K) ψ r x (r x) ≤ -4 * levy z t K ψ x (r x) := by
  obtain ⟨i,hi⟩ := d.all x
  have ⟨hc,hb⟩ := d.through hz ht hk ψ hm i
  unfold cost at hb
  have he : r (d.r i) = d.l i := by rw [← hr,hl]
  rcases hi with rfl|rfl
  · simp only [changePair,loss,he,hr,fun φ => cost_comm z t K φ (d.r i) (d.l i),
      fun φ => bare_comm t K φ (d.r i) (d.l i)]
    constructor <;> linarith
  · simp only [changePair,loss,hr,he,fun φ => cost_comm z t K φ (d.r i) (d.l i),
      fun φ => bare_comm t K φ (d.r i) (d.l i)]
    rw [show levy z t K ψ (d.r i) (d.l i) = levy z t K ψ (d.l i) (d.r i) by unfold levy; ring]
    constructor <;> linarith

theorem along (z : ℂ) (d : Cut X I) (r : X → X) (hr : ∀ i, r (d.l i) = d.r i)
    (hl : Function.Involutive r) (t K : ℝ) (ψ : Wave X) {i j : I} (h : i ≠ j) :
    changePair d (cost z t K) ψ r (d.l i) (d.l j) = 0 ∧
    changePair d (bare t K) ψ r (d.l i) (d.l j) = 0 ∧
    changePair d (cost z t K) ψ r (d.r i) (d.r j) = 0 ∧
    changePair d (bare t K) ψ r (d.r i) (d.r j) = 0 := by
  obtain ⟨b1,b2,b3,b4,c1,c2,c3,c4⟩ := d.inside z t K ψ h
  have he (k : I) : r (d.r k) = d.l k := by rw [← hr,hl]
  simp only [changePair,loss,hr,he,b1,b2,b3,b4,c1,c2,c3,c4]
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem change_le {z : ℂ} (hz : z * conj z = 1) (h : Even (L+3)) (a b : Bool) (u x : Site L) (ht : 0 ≤ t) (hk : 0 ≤ K)
    (ψ : Wave (Site L)) (hm : mass ψ = 1) :
    let y := x + project L (step b)
    let d := line h a u
    changePair d (cost z t K) ψ (flip a u) x y ≤ 0 ∧
    changePair d (bare t K) ψ (flip a u) x y ≤ 0 := by
  let y := x + project L (step b)
  let d := line h a u
  have hn : x ≠ y := neighbor_ne L x b
  have hr (i) : flip a u (d.l i) = d.r i := rfl
  by_cases he : near a u x ↔ near a u y
  · by_cases hx : near a u x
    · have hne : (⟨x,hx⟩ : {z // near a u z}) ≠ ⟨y,he.mp hx⟩ := fun e =>
        hn (congrArg Subtype.val e)
      obtain ⟨h1,h2,_⟩ := along z d _ hr (flip_sq _ _) t K ψ hne
      exact ⟨h1.le,h2.le⟩
    · let i : {z // near a u z} := ⟨flip a u x,(near_flip h a u _).mpr hx⟩
      let j : {z // near a u z} := ⟨flip a u y,(near_flip h a u _).mpr (mt he.mpr hx)⟩
      have hi : d.r i = x := flip_sq _ _ x
      have hj : d.r j = y := flip_sq _ _ y
      have hne : i ≠ j := fun e => hn (hi.symm.trans ((congrArg d.r e).trans hj))
      obtain ⟨_,_,h1,h2⟩ := along z d _ hr (flip_sq _ _) t K ψ hne
      rw [hi,hj] at h1 h2
      exact ⟨h1.le,h2.le⟩
  · obtain ⟨h1,h2⟩ := across hz d _ hr (flip_sq _ _) ht hk ψ hm x
    rw [flip_cross h a b u x he] at h1 h2
    exact ⟨h1,h2.trans (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by unfold levy; positivity))⟩

end XY.Square.Mirror
