module

public import XXZ.FacetTiles

/-!
# Space reflection positivity at every finite imaginary time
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

theorem on_line (r : X → X) (hr : ∀ i, r (d.l i) = d.r i) (hr' : Function.Involutive r)
    (ht : 0 ≤ t) (hk : 0 ≤ K) (x : X) : Twin d (link t K x (r x)) := by
  obtain ⟨i,rfl|rfl⟩ := d.all x
  · rw [hr]; exact through d ht hk i
  rw [← hr,hr',link_rev,hr]
  exact through d ht hk i

theorem pairing (h : Even (L+3)) (a b : Bool) (z x : Site L) (ht : 0 ≤ t) (hk : 0 ≤ K) :
    let y := x + project L (step b)
    Grows (line h a z) (link t K x y + link t K (Mirror.flip a z x) (Mirror.flip a z y)) := by
  let y := x + project L (step b)
  let d := line h a z
  change Grows d (link t K x y + link t K (Mirror.flip a z x) (Mirror.flip a z y))
  have hn : x ≠ y := neighbor_ne L x b
  have hr (i) : Mirror.flip a z (d.l i) = d.r i := rfl
  by_cases he : near a z x ↔ near a z y
  · by_cases hx : near a z x
    · have hne : (⟨x,hx⟩ : {w // near a z w}) ≠ ⟨y,he.mp hx⟩ := fun e =>
        hn (congrArg Subtype.val e)
      have hu := within d ht hk hne
      rw [← hr,← hr] at hu
      exact hu
    let i : {w // near a z w} := ⟨Mirror.flip a z x,(near_flip h a z _).mpr hx⟩
    let j : {w // near a z w} := ⟨Mirror.flip a z y,(near_flip h a z _).mpr (mt he.mpr hx)⟩
    have hi : d.r i = x := flip_sq _ _ x
    have hj : d.r j = y := flip_sq _ _ y
    have hne : i ≠ j := fun e => hn (hi.symm.trans ((congrArg d.r e).trans hj))
    have hu := within d ht hk hne
    rw [hi,hj,add_comm (link t K _ _)] at hu
    exact hu
  have hf : Mirror.flip a z x = y := flip_cross h a b z x he
  have hg : Mirror.flip a z y = x := by rw [← hf,flip_sq]
  rw [hf,hg,link_rev t K y x]
  suffices hc : Twin d (link t K x y) from (hc.add hc).grows
  rw [← hf]
  exact on_line _ hr (flip_sq _ _) ht hk x

theorem sum_link (a b : Bool) (z : Site L) (t K : ℝ) :
    ∑ x, link t K (Mirror.flip a z x) (Mirror.flip a z (x + project L (step b))) =
      ∑ x, link t K x (x + project L (step b)) := by
  let e := (flip_sq a z).toPerm
  by_cases h : a = b
  · simp only [flip_step,ite_eq_left h]
    let p := project L (step b)
    let g (x : Site L) := link t K x (x+p)
    convert Equiv.sum_comp (e.trans (Equiv.subRight p)) g using 1
    apply Finset.sum_congr rfl
    intro x _
    change link _ _ _ _ = link t K (Mirror.flip a z x - p) (Mirror.flip a z x - p + p)
    rw [sub_add_cancel,link_rev]
  simp only [flip_step,ite_eq_right h]
  exact Equiv.sum_comp e (fun x => link t K x (x + project L (step b)))

theorem space (h : Even (L+3)) (a : Bool) (z : Site L)
    (ht : 0 ≤ t) (hk : 0 ≤ K) (hp : 0 ≤ β) : Twin (line h a z) (Crown.raw t K β L) := by
  have he (b : Bool) := Grows.sum _ univ (fun x => pairing h a b z x ht hk)
  have hg := Grows.sum _ univ he
  simp only [sum_add_distrib,sum_link,← link_total] at hg
  rw [Crown.raw,Complex.coe_smul]
  have hc := hg.scale (show 0 ≤ β/2 by positivity)
  rw [← two_smul ℝ,smul_smul,show β/2*2=β by ring] at hc
  exact hc.exp

end XY.Square.Facet
