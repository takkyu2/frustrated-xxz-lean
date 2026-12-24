module

public import XXZ.BathVector

/-!
# The two off-diagonal expectations of a single arm
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bath

open Finset Matrix Mirror

variable {X I : Type} [Fintype X] [Fintype I] {L : ℕ}
  {ψ : Wave X} {u v w a c r s t K α β : ℝ} {i j : X} {B : Frame}

def toggle (σ : Config Arm) (p : Leg) (c d : Bool) :=
  Function.update (Function.update σ none c) (some p) d

theorem from_blank (p : Leg) : toggle blank p true true = light p := by
  funext q
  cases q <;> simp [toggle,blank,light,Function.update_apply]

theorem from_light (p : Leg) : toggle (light p) p false false = blank := by
  funext q
  cases q <;> simp [toggle,blank,light,Function.update_apply]

theorem from_other (s : ℝ) (p q : Leg) (h : p ≠ q) :
    state s (toggle (light q) p false true) = 0 := by
  apply at_zero
  · simp [toggle]
  intro e
  have he := congrFun e (some q)
  simp [toggle,h.symm,blank,light] at he

theorem hit_blank (s : ℝ) (p : Leg) :
    ((pauliX none * pauliX (some p)) *ᵥ state s) blank = s ∧
    ((skewY none * skewY (some p)) *ᵥ state s) blank = s := by
  have he := (congrArg (state s) (from_blank p)).trans (at_light s p)
  simp only [toggle] at he
  simp only [pauliX,skewY,← Matrix.mulVec_mulVec,Matrix.add_mulVec,Matrix.sub_mulVec,
    Pi.add_apply,Pi.sub_apply,ladder_action_dec,show blank none = false from rfl,
    Function.update_of_ne (show some p ≠ (none:Arm) by simp),show blank (some p) = false from rfl,
    Bool.not_false,Bool.false_eq_true,ite_false,ite_true,he,add_zero,sub_zero,and_self]

theorem hit_light (s : ℝ) (p q : Leg) :
    ((pauliX none * pauliX (some p)) *ᵥ state s) (light q) = (if p=q then 1 else 0) ∧
    ((skewY none * skewY (some p)) *ᵥ state s) (light q) = (if p=q then 1 else 0) := by
  by_cases h : p=q
  · subst q
    have he := (congrArg (state s) (from_light p)).trans (at_blank s)
    unfold toggle at he
    simp [pauliX,skewY,← Matrix.mulVec_mulVec,Matrix.add_mulVec,Matrix.sub_mulVec,ladder_action_dec,show light p none = true from rfl,
      show light p (some p) = true by simp [light],he]
  have he := from_other s p q h
  unfold toggle at he
  simp [pauliX,skewY,← Matrix.mulVec_mulVec,Matrix.add_mulVec,Matrix.sub_mulVec,ladder_action_dec,show light q none = true from rfl,
    show light q (some p) = false by simp [light,h],he,h]

theorem transverse (s : ℝ) (p : Leg) :
    obs (state s) .x .x none (some p) = 2*s ∧ obs (state s) .y .y none (some p) = 2*s := by
  simp only [obs,Probe.atSite,expand,(hit_blank s p).1,(hit_blank s p).2,
    (hit_light s p _).1,(hit_light s p _).2,sum_ite_eq,mem_univ,ite_true,mul_one,Complex.add_re,
    Complex.ofReal_re,two_mul,and_self]

end XY.Square.Bath
