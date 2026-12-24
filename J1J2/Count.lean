module

public import J1J2.CutFace

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Mirror Matrix

variable {L : ℕ}

/-- Associate one plaquette to each lower-left site so that every diagonal bond is counted once. -/
def diagonals (F : Site L → Site L → ℝ) (a : Bool) :=
  ∑ x, (F x (x + shift L a + shift L (!a)) +
    F (x + shift L (!a)) (x + shift L a))

theorem diagonal_axis (F : Site L → Site L → ℝ) (hf : ∀ i j, F i j = F j i)
    (a : Bool) : diagonals F a = diagonals F false := by
  cases a
  · rfl
  · apply Finset.sum_congr rfl
    intro x _
    change F x (x+shift L true+shift L false) + F (x+shift L false) (x+shift L true) =
      F x (x+shift L false+shift L true) + F (x+shift L true) (x+shift L false)
    rw [add_right_comm, hf (x+shift L false)]

theorem diagonal_flip (F : Site L → Site L → ℝ) (hf : ∀ i j, F i j = F j i)
    (a : Bool) (u : Site L) :
    diagonals (fun i j => F (flip a u i) (flip a u j)) a = diagonals F a := by
  let e := (flip_sq a u).toPerm.trans (Equiv.subRight (shift L a))
  let g (x : Site L) := F x (x + shift L a + shift L (!a)) +
    F (x + shift L (!a)) (x + shift L a)
  refine Eq.trans ?_ (Equiv.sum_comp e g)
  apply Finset.sum_congr rfl
  intro x _
  change F (flip a u x) (flip a u (x + shift L a + shift L (!a))) +
    F (flip a u (x + shift L (!a))) (flip a u (x + shift L a)) = g (flip a u x - shift L a)
  rw [flip_tangent,flip_tangent,flip_step,ite_eq_left rfl]
  unfold g shift
  rw [sub_add_cancel,hf (flip a u x),hf (flip a u x + _),add_comm]

def change {I : Type} [Fintype I] (d : Cut (Site L) I) (ψ : Wave (Site L))
    (E : Wave (Site L) → ℝ) := E (d.first ψ) + E (d.second ψ) - 2*E ψ

/-- Paired losses of the two diagonals add to twice the energy change. -/
theorem sum_diagonal_change (h : Even (L+3)) (a : Bool) (u : Site L)
    (F : EdgeValue L) (hf : ∀ ψ i j, F ψ i j = F ψ j i) (ψ : Wave (Site L)) :
    diagonals (changePair (line h a u) F ψ (Mirror.flip a u)) a =
      2 * change (line h a u) ψ (fun φ => diagonals (F φ) false) := by
  have he : diagonals (changePair (line h a u) F ψ (Mirror.flip a u)) a =
      diagonals (Mirror.loss (line h a u) F ψ) a +
      diagonals (fun i j => Mirror.loss (line h a u) F ψ (flip a u i) (flip a u j)) a := by
    rw [diagonals,diagonals,diagonals,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by unfold changePair; ring
  rw [he]
  have hs : ∀ i j, Mirror.loss (line h a u) F ψ i j = Mirror.loss (line h a u) F ψ j i := by
    intro i j
    unfold Mirror.loss
    rw [hf _ i j,hf _ i j,hf _ i j]
  rw [diagonal_flip _ hs,diagonal_axis _ hs]
  simp only [diagonals,Mirror.loss,change,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  ring

theorem sum_bare_change (h : Even (L+3)) (a : Bool) (u : Site L)
    (t K : ℝ) (ψ : Wave (Site L)) :
    (∑ x, changePair (line h a u) (bare t K) ψ (Mirror.flip a u) x (x + shift L a)) =
    2 * change (line h a u) ψ (Mirror.total (bare t K)) := by
  have hh := sum_change h a u (bare t K) (bare_comm _ _) ψ
  have hv : (∑ x, changePair (line h a u) (bare t K) ψ (Mirror.flip a u)
      x (x + shift L (!a))) = 0 :=
    Finset.sum_eq_zero fun x _ =>
      same_side h a u t K ψ (neighbor_ne L x (!a)) (near_tangent a u x).symm
  dsimp only at hh
  rw [Fintype.sum_bool] at hh
  unfold shift at hv
  cases a
  · rw [Bool.not_false] at hv
    simpa only [shift,change,hv,zero_add] using hh
  · rw [Bool.not_true] at hv
    simpa only [shift,change,hv,add_zero] using hh

end FrustratedXXZ
