module

public import J1J2.HalfSupport

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Mirror Matrix
open scoped ComplexOrder

variable {L : ℕ} {t K g : ℝ} {ψ : Wave (Site L)}
  {h : Even (L+3)} {a : Bool} {u : Site L}

/-- The separated halves have no matrix element at a null Schmidt vector. -/
theorem internal_edge (d : Cut (Site L) {x // near a u x}) (hd : d = line h a u)
    (hp : (d.pack ψ).PosSemidef) (t K : ℝ) {x y : Site L}
    (hn : x ≠ y) (he : near a u x ↔ near a u y) :
    (∀ v, d.pack ψ *ᵥ v = 0 → probe d ψ v (edgeH t K x y) = 0) ∧
      RightAction d ψ (edgeH t K x y) := by
  subst d
  let d := line h a u
  by_cases hx : near a u x
  · let i : {z // near a u z} := ⟨x,hx⟩
    let j : {z // near a u z} := ⟨y,he.mp hx⟩
    exact ⟨fun _ hv => probe_ll hv t K i j,
      RightAction.stable ((left_knows d ψ i).edge (left_knows d ψ j) t K)⟩
  let i : {z // near a u z} := ⟨flip a u x,(near_flip h a u _).mpr hx⟩
  let j : {z // near a u z} := ⟨flip a u y,(near_flip h a u _).mpr (mt he.mpr hx)⟩
  have hi : d.r i = x := flip_sq _ _ x
  have hj : d.r j = y := flip_sq _ _ y
  have hij : i ≠ j := fun e => hn (hi.symm.trans ((congrArg d.r e).trans hj))
  rw [← hi,← hj]
  exact ⟨fun _ hv => probe_rr hp hv t K hij,RightAction.edge_rr d ψ t K hij⟩

theorem normal_edge (hp : ((line h a u).pack ψ).PosSemidef)
    (ht : 0 < t) (hk : 0 ≤ K) (x : Site L) (hx : ¬ (near a u x ↔ near a u (x+shift L a))) :
    let d := line h a u
    let y := x + shift L a
    (∀ v, probe d ψ v (edgeH t K x y) ≤ 0) ∧
    ((∀ v, d.pack ψ *ᵥ v = 0 → probe d ψ v (edgeH t K x y) = 0) →
      Knows (stableHalf d ψ) x ∧ Knows (stableHalf d ψ) y) := by
  let d := line h a u
  dsimp only
  rw [← show flip a u x = x + shift L a from flip_cross h a a u x hx]
  have he (i) : (∀ v, probe d ψ v (edgeH t K (d.l i) (d.r i)) ≤ 0) ∧
      ((∀ v, d.pack ψ *ᵥ v = 0 → probe d ψ v (edgeH t K (d.l i) (d.r i)) = 0) →
      Knows (stableHalf d ψ) (d.r i)) :=
    ⟨fun v => probe_across hp ht.le hk v i,
      fun hz => (right_knows d ψ i).mpr (killed hp ht hk hz)⟩
  obtain ⟨i,hi|hi⟩ := d.all x
  · rw [hi,show flip a u (d.l i) = d.r i from rfl]
    exact ⟨(he i).1,fun hz => ⟨left_knows d ψ i,(he i).2 hz⟩⟩
  rw [hi,show flip a u (d.r i) = d.l i from flip_sq a u i.val,edgeH_swap]
  exact ⟨(he i).1,fun hz => ⟨(he i).2 hz,left_knows d ψ i⟩⟩

theorem probe_square (hp : ((line h a u).pack ψ).PosSemidef)
    (ht : 0 < t) (hk : 0 ≤ K) {v} (hv : (line h a u).pack ψ *ᵥ v = 0) (x : Site L) :
    let f := probe (line h a u) ψ v
    let p := shift L a
    let q := shift L (!a)
    f (edgeH t K x (x+p)) + f (edgeH t K (x+q) (x+p+q)) +
    f (edgeH (-t) K x (x+p+q)) + f (edgeH (-t) K (x+q) (x+p)) ≤ 0 := by
  let d := line h a u
  let p := shift L a
  let q := shift L (!a)
  have hx := near_tangent a u x
  have hy := near_tangent a u (x+p)
  dsimp only
  by_cases he : near a u x ↔ near a u (x+p)
  · have hz {x y} (hn : x ≠ y) (hs : near a u x ↔ near a u y) (s : ℝ) :=
      (internal_edge d rfl hp s K hn hs).1 v hv
    have hn : x+q ≠ x+p+q := fun e => neighbor_ne L x a (add_right_cancel e)
    rw [hz (neighbor_ne L x a) he,hz hn (hx.trans (he.trans hy.symm)),
      hz (face_ne x a).1 (he.trans hy.symm),hz (face_ne x a).2 (hx.trans he)]
    norm_num
  have hf : flip a u x = x+p := flip_cross h a a u x he
  have hf' : flip a u (x+q) = x+p+q := by rw [flip_tangent,hf]
  rw [← hf',← hf]
  by_cases hn : near a u x
  · exact probe_bridge hp ht.le hk v ⟨x,hn⟩ ⟨x+q,hx.mpr hn⟩
  let i : {z // near a u z} := ⟨flip a u x,(near_flip h a u x).mpr hn⟩
  let j : {z // near a u z} := ⟨flip a u (x+q),(near_flip h a u _).mpr (mt hx.mp hn)⟩
  have hb := probe_bridge hp ht.le hk v i j
  change probe d ψ v (edgeH t K (d.l i) (d.r i)) +
        probe d ψ v (edgeH t K (d.l j) (d.r j)) +
        probe d ψ v (edgeH (-t) K (d.l i) (d.r j)) +
        probe d ψ v (edgeH (-t) K (d.l j) (d.r i)) ≤ 0 at hb
  rw [show d.r i = x from flip_sq _ _ x,show d.r j = x+q from flip_sq _ _ (x+q),
    edgeH_swap t K (d.l i),edgeH_swap t K (d.l j),
    edgeH_swap (-t) K (d.l i),edgeH_swap (-t) K (d.l j),add_right_comm] at hb
  exact hb

end FrustratedXXZ
