module

public import J1J2.SeamPlane

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

namespace Seam

open XY Matrix Finset SquareBand
open scoped MatrixOrder

variable {X Y Z : Type} [Fintype X] [Fintype Y]
variable {m : Table Z} {U : Op X}

theorem far (hm : Valid m) (hu : IsGate U)
    (f : X ↪ Z) (g : Y ↪ Z) (hd : ∀ x y, f x ≠ g y) :
    pull g (post m f U) = pull g m := by
  obtain ⟨F,i,j,rfl,rfl⟩ := pick_union f g
  have hd' : ∀ x y, i x ≠ j y := fun x y e => hd x y (congrArg (inPatch F) e)
  rw [← pull_comp,post_restrict,← pull_comp]
  funext w
  have he := (isGate_extend i hu).fixed (disjoint_commute j i (wordOp w) U
    (fun y x e => hd' x y e.symm))
  have hr := hm.rep (inPatch F)
  rw [pull_apply,post_eval hr]
  change moment (pull (inPatch F) m) (act (extendOp i U) (wordOp (relabel j w))) = _
  rw [← extend_word,he,extend_word,hr.word]
  rfl

theorem post_valid (hm : Valid m) (hu : IsGate U) (f : X ↪ Z) : Valid (post m f U) := by
  apply hm.post_state
  have h := far hm hu f (inPatch ∅) (by simp [inPatch])
  exact (congrFun h []).trans hm.unit

theorem local_gate (hm : Valid m) (g : Y ↪ Z) (f : X ↪ Y) :
    pull g (post m (f.trans g) U) =
      basisChange (pull g m) (extendOp f U) := by
  rw [post_restrict,post_eval (hm.rep _)]
  rfl

theorem repeat_change (w : Table Y) (A B : Op Y) :
    basisChange (basisChange w A) B = basisChange w (B*A) := by
  funext v
  change moment (basisChange w A) _ = _
  rw [basisChange_moment,basisChange,act_comp]

theorem no_change (w : Table Y) (hw : Rep w) : basisChange w 1 = w := by
  funext v
  simp [basisChange,act,hw.word]

def patch (x j : ℤ) : Patch ↪ Cell where
  toFun p := (x+p.1.val,4*j+1+p.2.val)
  inj' := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    simp at h
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)

def small (i : Fin 2) : Bool ↪ Patch where
  toFun b := (i,if b then 3 else 2)
  inj' := by decide +revert

def across (p : Cell) : Bool ↪ Cell where
  toFun b := (p.1,4*p.2 + if b then 4 else 3)
  inj' := by
    intro a b h
    cases a <;> cases b <;> simp at h ⊢

def tag (x j : ℤ) (a : Fin 2) : Cell := (x+a.val,j)

theorem across_eq (x j : ℤ) (a : Fin 2) :
    across (tag x j a) = (small a).trans (patch x j) := by
  apply Function.Embedding.ext
  intro b
  cases b
  · change (x+a.val,4*j+3) = (x+a.val,4*j+1+(2:ℤ))
    simp only [Prod.mk.injEq, true_and]
    ring
  · change (x+a.val,4*j+4) = (x+a.val,4*j+1+(3:ℤ))
    simp only [Prod.mk.injEq, true_and]
    ring

theorem elsewhere (p : Cell) (x j : ℤ) (h₀ : p ≠ tag x j 0) (h₁ : p ≠ tag x j 1) :
    ∀ a b, across p a ≠ patch x j b := by
  rintro a ⟨i,k⟩ e
  have ex : p.1 = x+i.val := congrArg Prod.fst e
  have ey : 4*p.2+(if a then 4 else 3) = 4*j+1+k.val := congrArg Prod.snd e
  have ej : p.2 = j := by split at ey <;> omega
  have hp : p = tag x j i := Prod.ext ex ej
  fin_cases i
  · exact h₀ hp
  exact h₁ hp

end Seam

end FrustratedXXZ
