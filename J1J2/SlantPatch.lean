module

public import J1J2.SlantCore

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ.Slant

open XY XY.Square XY.Square.Instrument XY.Square.Switch Neel Finset Matrix

variable {ω η : State} {k : Cell → ℝ} {I O : Type} [Fintype I] [Fintype O]

def base (a b : Bool) : Cell :=
  if b then (if a then diagStep a else step false) else 0

def factor (a b : Bool) : ℝ := if b && a then -1 else 1

def wire (a : Bool) (w : O → ℝ) (z : O × Bool) := factor a z.2 * w z.1

theorem wire_norm (a : Bool) (w : O → ℝ) :
    (∑ z, (wire a w z)^2) = 2*∑ y, (w y)^2 := by
  cases a <;> simp [Fintype.sum_prod_type,wire,factor,two_mul,sum_add_distrib]

theorem plot (a : Bool) (i : I ↪ Cell) (j : O ↪ Cell) :
    ∃ (s : Finset Cell) (_ : s.Nonempty) (v : I ↪ s) (p : O × Bool ↪ bonds s),
      (grid s).Interior v ∧ (∀ x, (v x).val = i x) ∧
      (∀ z, ((grid s).site (p z)).val = j z.1 + base a z.2) ∧
      (∀ z, (grid s).axis (p z) = z.2) := by
  let f (z : O × Bool) := j z.1 + base a z.2
  let F := univ.image i ∪ univ.image f
  let r : I ↪ F := ⟨fun x => ⟨i x,mem_union_left _ (mem_image_of_mem i (mem_univ x))⟩,
    fun _ _ h => i.injective (congrArg Subtype.val h)⟩
  let t (z : O × Bool) : F := ⟨f z,mem_union_right _ (mem_image_of_mem f (mem_univ z))⟩
  obtain ⟨s,hs,v,_,hv,hi,_,_⟩ := region (inPatch F) j false
  choose p hp ha using fun z => (hv (t z) z.2).1
  have hq (z) : ((grid s).site (p z)).val = f z := by rw [hp,hi]; rfl
  have hinj : Function.Injective p := by
    rintro ⟨x,b⟩ ⟨y,c⟩ he
    have hb : b = c := (ha _).symm.trans ((congrArg (grid s).axis he).trans (ha _))
    subst c
    have ht : f (x,b) = f (y,b) := by rw [← hq,← hq,he]
    exact Prod.ext (j.injective (add_right_cancel ht)) rfl
  exact ⟨s,hs,r.trans v,⟨p,hinj⟩,fun x => hv (r x),fun x => hi (r x),hq,ha⟩

theorem increments (a : Bool) (x y : Cell) (u w : ℝ) (k : Cell → ℝ) :
    (∑ b : Bool, u * (factor a b * w) *
      (k (y + base a b - x) - k (y + base a b + step b - x))) =
      u*w*(k (y-x)-k (y+diagStep a-x)) := by
  cases a
  · simp only [base,factor,diagStep,Fintype.sum_bool,Bool.false_eq_true,ite_true,
      ite_false,Bool.and_false,add_zero,add_assoc]
    ring
  simp [base,factor,diagStep,sub_add_cancel,← add_sub_assoc]
  ring

end FrustratedXXZ.Slant
