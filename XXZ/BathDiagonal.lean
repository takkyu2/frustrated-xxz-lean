module

public import XXZ.BathFlip

/-!
# Longitudinal and auxiliary occupations for the star
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bath

open Finset Matrix Mirror

variable {X I : Type} [Fintype X] [Fintype I] {L : ℕ}
  {ψ : Wave X} {u v w a c r s t K α β : ℝ} {i j : X} {B : Frame}

theorem diag (i : X) (a b : ℝ) (ψ : Wave X) (σ : Config X) :
    ((Probe.z a b).atSite i *ᵥ ψ) σ = ((if σ i then b else a : ℝ):ℂ) * ψ σ := by
  simp only [Probe.atSite,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,number_action]
  cases σ i <;> simp; ring

theorem on_arm (s a b : ℝ) (p : Leg) :
    point (state s) (.z a b) (some p) = a + s^2*(b+3*a) := by
  rw [point_z,state_mass]
  have he : ev (state s) (hop (some p) (some p)) = (s:ℂ)^2 := by
    rw [expand]
    simp only [number_action,light,blank,Bool.false_eq_true,ite_false,decide_eq_true_eq]
    simp only [sum_ite_eq,mem_univ,ite_true,zero_add,at_light,pow_two]
  rw [he,← Complex.ofReal_pow,Complex.ofReal_re,denom]
  ring

theorem diag_pair (s a : ℝ) (p : Leg) :
    obs (state s) Z (.z a (-1)) none (some p) = a + s^2*(1-3*a) := by
  have he (q : Leg) :
      ((Z.atSite none * (Probe.z a (-1)).atSite (some p)) *ᵥ state s) (light q) =
        -(a:ℂ)*s + if p=q then (1+(a:ℂ))*s else 0 := by
    rw [Z,← Matrix.mulVec_mulVec,diag,diag,at_light]
    by_cases h : p=q <;> simp [light,h]; ring
  have hb : ((Z.atSite none * (Probe.z a (-1)).atSite (some p)) *ᵥ state s) blank = (a:ℂ) := by
    rw [Z,← Matrix.mulVec_mulVec,diag,diag,at_blank]
    simp [blank]
  rw [obs,expand,hb]
  simp only [he,sum_add_distrib,sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,Leg,
    Fintype.card_prod,Fintype.card_bool,nsmul_eq_mul]
  norm_num [Complex.add_re,Complex.mul_re,Complex.mul_im]
  ring

def profit (B : Frame) (s : ℝ) :=
  2*B.c*(B.u+B.v)*s + B.w*(B.a + s^2*(1-3*B.a)) -
  ((B.u+B.v)*B.c^2*(B.r+s^2*(B.r⁻¹+3*B.r)) + B.w*(B.a^2+s^2*(1+3*B.a^2)))/2

theorem star (B : Frame) (s : ℝ) (p : Leg) :
    graft B (state s) none (some p) = profit B s := by
  rw [graft,(transverse s p).1,(transverse s p).2,diag_pair,due,on_arm,on_arm,profit]
  ring

end XY.Square.Bath
