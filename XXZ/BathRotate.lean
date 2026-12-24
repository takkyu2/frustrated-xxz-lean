module

public import XXZ.BathRead

/-!
# Rotating the physical energy after all auxiliary terms have disappeared
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bath

open Finset Matrix Mirror

variable {X I : Type} [Fintype X] [Fintype I] {L : ℕ}
  {ψ : Wave X} {u v w a c r s t K α β : ℝ} {i j : X} {B : Frame}

theorem bare_bond (t K : ℝ) (ψ : Wave X) (h : i ≠ j) :
    -4 * bare t K ψ i j =
      2*t * obs ψ .x .x i j - 2*t * obs ψ .y .y i j - K * obs ψ Z Z i j := by
  have he := pair_xy ψ h
  rw [pair_pure,ev_sub,Complex.sub_re] at he
  have hz (x : X) : pauliZ x = (-2:ℂ) • spinZ x := by
    rw [pauliZ,spinZ]
    push_cast
    module
  rw [bare,obs,obs,obs,at_Z,at_Z,hz,hz,Matrix.smul_mul,Matrix.mul_smul,ev_smul,ev_smul]
  change -4 * _ = 2*t * (ev ψ (pauliX i * pauliX j)).re -
    2*t * (ev ψ (skewY i * skewY j)).re - _
  simp only [Complex.neg_im,Complex.neg_re,Complex.mul_re,Complex.mul_im,
    Complex.re_ofNat,Complex.im_ofNat]
  linear_combination 2*t*he

def Frame.rot (B : Frame) : Frame :=
  ⟨B.w,B.v,B.u,B.a,B.c,B.r,B.hw,B.hv,B.hu,B.hr⟩

theorem rotate (B : Frame) (ψ : Wave (Site L)) :
    ∃ φ : Wave (Site L), mass φ = mass ψ ∧ raw B.rot φ = raw B ψ := by
  obtain ⟨U,hu⟩ := Tilt.exists_unit (Site L) (c := 0) (s := 1) le_rfl (by norm_num)
  refine ⟨U *ᵥ ψ,act_norm hu.unit _,sum_congr rfl fun b _ => sum_congr rfl fun i _ => ?_⟩
  simp only [base,Frame.rot,obs,at_Z,show ∀ j : Site L, Probe.x.atSite j = pauliX j from fun _ => rfl,
    show ∀ j : Site L, Probe.y.atSite j = skewY j from fun _ => rfl,RotorBox.ev_gate,hu.unit.act_mul,
    hu.xx,hu.yy,hu.zz,Complex.ofReal_zero,Complex.ofReal_one,zero_smul,one_smul,zero_add,zero_sub,
    neg_mul,mul_neg,neg_neg]
  ring

theorem gauge (h : Even (L+3)) (B : Frame) (hu : B.u = 2*t) (hv : B.v = 2*t) (hw : B.w = K)
    (ψ : Wave (Site L)) :
    ∃ φ : Wave (Site L), mass φ = mass ψ ∧ -4 * Mirror.total (bare t K) φ = raw B ψ := by
  have ho := even_iff_two_dvd.mp h
  let F := univ.filter fun i : Site L => shade ho i = 0
  obtain ⟨U,hg,ha,hb,hc⟩ := RotorBox.half_turn F
  refine ⟨U *ᵥ ψ,act_norm hg _,?_⟩
  simp only [Mirror.total,raw,Finset.mul_sum]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro i _
  let e : Edge L := (i,b)
  have hh : e.1 ∈ F ↔ tip e ∉ F := by
    simp only [F,mem_filter,mem_univ,true_and,shade_tip]
    exact (show ∀ j : ZMod 2, j = 0 ↔ ¬j+1=0 by decide) _
  rw [bare_bond _ _ _ (neighbor_ne L i b)]
  change 2*t * obs _ .x .x e.1 (tip e) - 2*t * obs _ .y .y e.1 (tip e) -
    K * obs _ Z Z e.1 (tip e) = base B ψ e.1 (tip e)
  by_cases hm : e.1 ∈ F
  · simp only [base,hu,hv,hw,obs,at_Z,show ∀ j : Site L, Probe.x.atSite j = pauliX j from fun _ => rfl,
      show ∀ j : Site L, Probe.y.atSite j = skewY j from fun _ => rfl,RotorBox.ev_gate,hg.act_mul,
      ha,hb,hc,hm,hh.mp hm,ite_false,ite_true,neg_mul,ev_neg,Complex.neg_re]
    ring
  have hn : tip e ∈ F := by tauto
  simp only [base,hu,hv,hw,obs,at_Z,show ∀ j : Site L, Probe.x.atSite j = pauliX j from fun _ => rfl,
    show ∀ j : Site L, Probe.y.atSite j = skewY j from fun _ => rfl,RotorBox.ev_gate,hg.act_mul,
    ha,hb,hc,hm,hn,ite_false,ite_true,mul_neg,ev_neg,Complex.neg_re]
  ring

end XY.Square.Bath
