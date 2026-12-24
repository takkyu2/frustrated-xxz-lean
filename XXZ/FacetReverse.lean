module

public import XXZ.FacetFace

/-!
# Time reflection of a cyclic positive transfer law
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

variable {Y Z : Type} (q : Face Y) {k : Z → Z → ℝ}

def doubleEdge (q : Face Y) (k : Z → Z → ℝ) (i j : Y) (u : Y → Z) :=
  Real.sqrt (k (u i) (u j)) * Real.sqrt (k (u (q.rev i)) (u (q.rev j)))

theorem edge_good (hg : Good k) (hk : ∀ i j, 0 ≤ k i j)
    (hs : ∀ i j, k i j = k j i) (i j : Y)
    (hc : ¬(q.left i ↔ q.left j) → q.rev i = j) :
    split (q.stitch Z) (doubleEdge q k i j) := by
  unfold split
  by_cases h : q.left i ↔ q.left j
  · convert Good.atom (fun w : q.Half → Z => Real.sqrt (k (w (q.pick i)) (w (q.pick j)))) using 1
    funext x y
    by_cases hi : q.left i
    · rw [doubleEdge,q.get_left hi,q.get_left (h.mp hi),q.cross_left hi,q.cross_left (h.mp hi)]
    have hj := mt h.mpr hi
    rw [doubleEdge,q.get_right hi,q.get_right hj,q.cross_right hi,q.cross_right hj,mul_comm]
  have hr := hc h
  subst j
  convert hg.comp (fun x : q.Half → Z => x (q.pick i)) using 1
  funext x y
  rw [doubleEdge,q.inv,hs _ (q.stitch Z (x,y) i),Real.mul_self_sqrt (hk _ _)]
  by_cases hi : q.left i
  · rw [q.get_left hi,q.cross_left hi]
  rw [q.get_right hi,q.cross_right hi,hs]

variable {m : ℕ} [NeZero m]

def Reverses (q : Face (Fin m)) : Prop :=
  (∀ i, q.rev (i+1) + 1 = q.rev i) ∧
  (∀ i, ¬(q.left i ↔ q.left (i+1)) → q.rev i = i+1)

theorem cycle_time {q : Face (Fin m)} (hq : Reverses q)
    (ht : 0 < t) (hk : 2*t < K) (hp : 0 ≤ β) :
    split (q.stitch (Config (Site L))) (cycle t K β) := by
  let k := slice t K β (L:=L)
  let p := (Equiv.addRight (1:Fin m)).trans q.inv.toPerm
  have he (w : Film L m) :
      cycle t K β w = ∏ i, doubleEdge q k i (i+1) w := by
    let f (i : Fin m) := Real.sqrt (k (w i) (w (i+1)))
    have hu (i : Fin m) : doubleEdge q k i (i+1) w = f i * f (p i) := by
      change f i * Real.sqrt (k (w (q.rev i)) (w (q.rev (i+1)))) =
        f i * Real.sqrt (k (w (q.rev (i+1))) (w (q.rev (i+1)+1)))
      rw [hq.1 i]
      simp only [k,slice_rev t K β (w (q.rev (i+1))) (w (q.rev i))]
    simp_rw [hu]
    rw [prod_mul_distrib,Equiv.prod_comp p f,← prod_mul_distrib]
    exact prod_congr rfl fun i _ => (Real.mul_self_sqrt (slice_nn ht hk hp _ _)).symm
  unfold split
  simp_rw [he]
  exact Good.prod _ _ fun i _ => edge_good q (time t K β L) (slice_nn ht hk hp)
    (slice_rev t K β) i (i+1) (hq.2 i)

end XY.Square.Facet
