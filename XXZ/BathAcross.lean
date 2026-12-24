module

public import XXZ.BathOpposite

/-!
# The physical gain at the cutting line covers both capped arms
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

def change (h : Even (L+3)) (B : Frame) (f : Bool) (φ : Wave (Node L))
    (a : Bool) (y : Site L) (b : Bool) (x : Site L) : ℝ :=
  let d := splitGrid h a y
  let z := opposite a b y x
  evaluate B f (d.front φ) b x + evaluate B f (d.front φ) b z +
    evaluate B f (d.back φ) b x + evaluate B f (d.back φ) b z -
    2 * (evaluate B f φ b x + evaluate B f φ b z)

theorem change_across (h : Even (L+3)) (B : Frame) (f : Bool) (φ : Wave (Node L))
    (hc : ¬(near a y x ↔ near a y (x + project L (step b)))) :
    4 * (evaluate B true φ b x - evaluate B f φ b x) ≤ change h B f φ a y b x := by
  let z := x + project L (step b)
  let d := splitGrid h a y
  obtain ⟨hl,hr,he⟩ := crossed h hc
  have hu : 2 * evaluate B true φ b x ≤
      evaluate B f (d.front φ) b x + evaluate B f (d.back φ) b x := by
    by_cases hn : near a y x
    · let i : {p : Node L // part a y p} := ⟨site x,hn⟩
      let j : {p : Node L // part a y p} := ⟨rev b z,by simpa [z,part,place,rev] using hn⟩
      have ht := after d i j f B φ
      rw [show d.r i = site z from hl, show d.r j = fwd b x from hr] at ht
      exact ht
    · have hk : near a y z := by unfold z; tauto
      let i : {p : Node L // part a y p} := ⟨site z,hk⟩
      let j : {p : Node L // part a y p} := ⟨fwd b x,hk⟩
      have ht := after d i j f B φ
      have hi : d.r i = site x := by
        change switch a y (site (x + project L (step b))) = _
        rw [← hl]; exact switch_sq _ _ _
      have hj : d.r j = rev b z := by
        change switch a y (fwd b x) = _
        rw [← hr]; exact switch_sq _ _ _
      rw [hi,hj,score_symm,rate_symm,rate_symm f B (d.back φ)] at ht
      exact ht
  dsimp only [change]
  rw [he]
  unfold d at hu
  linarith only [hu]

end XY.Square.Bath
