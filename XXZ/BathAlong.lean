module

public import XXZ.BathAcross

/-!
# The four-spin score is transported exactly on uncut bonds
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bath

open Finset Matrix Mirror

variable {X I : Type} [Fintype X] [Fintype I] {L : ℕ}
  {ψ : Wave X} {u v w a c r s t K α β : ℝ} {i j : X} {B : Frame}
variable {a b : Bool} {x y : Site L} {φ : Wave (Node L)}

theorem change_along (h : Even (L+3)) (B : Frame) (f : Bool) (φ : Wave (Node L))
    (hc : near a y x ↔ near a y (x + project L (step b))) :
    change h B f φ a y b x = 0 := by
  let z := x + project L (step b)
  let d := splitGrid h a y
  dsimp only [change]
  rw [opposite_val,opposite_val,opposite_val]
  dsimp only [evaluate]
  apply sub_eq_zero.mpr
  by_cases hn : near a y x
  · let i : {p : Node L // part a y p} := ⟨site x,hn⟩
    let j : {p : Node L // part a y p} := ⟨rev b z,by simpa [z,part,place,rev] using hn⟩
    let k : {p : Node L // part a y p} := ⟨site z,hc.mp hn⟩
    let l : {p : Node L // part a y p} := ⟨fwd b x,hc.mp hn⟩
    exact carried f B d φ i j k l
  let pick (p : Node L) (hp : ¬part a y p) : {p : Node L // part a y p} :=
    ⟨switch a y p,(part_flip h a y p).mpr hp⟩
  let i := pick (site x) hn
  let j := pick (rev b z) (by simpa [z,part,place,rev] using hn)
  let k := pick (site z) (mt hc.mpr hn)
  let l := pick (fwd b x) (mt hc.mpr hn)
  have he := carried f B d φ i j k l
  rw [show d.r i = site x from switch_sq _ _ _,show d.r j = rev b z from switch_sq _ _ _,
    show d.r k = site z from switch_sq _ _ _,show d.r l = fwd b x from switch_sq _ _ _] at he
  change rate f B (d.front φ) (site x) (rev b z) (site z) (fwd b x) +
    rate f B (d.front φ) (d.l i) (d.l j) (d.l k) (d.l l) +
    rate f B (d.back φ) (site x) (rev b z) (site z) (fwd b x) +
    rate f B (d.back φ) (d.l i) (d.l j) (d.l k) (d.l l) =
    2 * (rate f B φ (site x) (rev b z) (site z) (fwd b x) +
      rate f B φ (d.l i) (d.l j) (d.l k) (d.l l))
  linarith only [he]

theorem change_ge (h : Even (L+3)) (B : Frame) (f : Bool) (φ : Wave (Node L))
    (a : Bool) (y : Site L) (b : Bool) (x : Site L) :
    0 ≤ change h B f φ a y b x := by
  by_cases hc : near a y x ↔ near a y (x + project L (step b))
  · exact (change_along h B f φ hc).ge
  apply le_trans _ (change_across h B f φ hc)
  apply mul_nonneg (by norm_num)
  apply sub_nonneg.mpr
  cases f
  · exact le_max_left _ _
  exact le_rfl

theorem cutting (h : Even (L+3)) (a : Bool) (x : Site L) :
    ¬(near a (x+project L (step a)) x ↔ near a (x+project L (step a)) (x+project L (step a))) := by
  have he := near_flip h a (x + project L (step a)) x
  rw [start_cross] at he
  tauto

end XY.Square.Bath
