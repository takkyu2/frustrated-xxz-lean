module

public import XXZ.BathInside

/-!
# Local diagonal debits for the two unused spin copies
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Bath

open Finset Matrix Mirror

variable {X I : Type} [Fintype X] [Fintype I] {L : ℕ}
  {ψ : Wave X} {u v w a c r s t K α β : ℝ} {i j : X}

theorem charge (ψ : Wave X) (A B : Op X) (hr : 0 < r) :
    2 * (ev ψ (Aᴴ * B)).re ≤ r * (ev ψ (Aᴴ * A)).re + r⁻¹ * (ev ψ (Bᴴ * B)).re := by
  let W := (r:ℂ) • A - B
  have he : 0 ≤ (ev ψ (Wᴴ * W)).re := by rw [ev_square,Complex.ofReal_re]; exact mass_nonneg _
  have h : (ev ψ (Bᴴ * A)).re = (ev ψ (Aᴴ * B)).re := by
    rw [← Complex.conj_re (ev ψ _),← ev_adjoint,conjTranspose_mul,conjTranspose_conjTranspose]
  simp only [W,conjTranspose_sub,conjTranspose_smul,Complex.star_def,Complex.conj_ofReal,
    Matrix.sub_mul,Matrix.mul_sub,Matrix.smul_mul,Matrix.mul_smul,ev_sub,ev_smul,
    Complex.sub_re,Complex.re_ofReal_mul,h] at he
  apply le_of_mul_le_mul_left _ hr
  rw [mul_add,← mul_assoc r r⁻¹,mul_inv_cancel₀ hr.ne']
  linarith only [he]

theorem point_z (ψ : Wave X) (a b : ℝ) (i : X) :
    point ψ (.z a b) i = a*mass ψ + (b-a)*(ev ψ (hop i i)).re := by
  simp only [point,Probe.atSite,ev_add,ev_smul,ev_one,Complex.add_re,Complex.re_ofReal_mul,Complex.ofReal_re]

theorem edge_debit (ψ : Wave X) {A : Op X} (i : X) (ha : Aᴴ*A=1)
    (hc : ∀ b, Commute A (ladder i b)) (hr : 0 < r) :
    2 * (ev ψ (ladder i false * A)).re ≤ point ψ (.z r r⁻¹) i := by
  have he := charge ψ (ladder i true) (hop i i * A) hr
  have hn : Aᴴ * hop i i * (hop i i * A) = hop i i := by
    have h : Commute A (hop i i) := (hc true).mul_right (hc false)
    rw [mul_assoc,← mul_assoc (hop i i),number_square,← h.eq,← mul_assoc,ha,one_mul]
  have hs : ladder i false * hop i i = ladder i false := by
    rw [hop,← mul_assoc,eq_sub_of_add_eq (anti_commute i),Matrix.sub_mul,one_mul,
      hop,Matrix.mul_assoc,ladder_nilpotent,mul_zero,sub_zero]
  rw [ladder_adj,show (!true) = false from rfl,← mul_assoc,hs,conjTranspose_mul,hop_adj,hn,
    eq_sub_of_add_eq (anti_commute i),ev_sub,ev_one,Complex.sub_re,Complex.ofReal_re] at he
  rw [point_z]
  unfold hop at *
  linarith only [he]

theorem x_debit (ψ : Wave X) (h : i ≠ j) (hr : 0 < r) :
    obs ψ .x .x i j ≤ point ψ (.z r r⁻¹) i := by
  have he := edge_debit ψ (A := pauliX j) i (by rw [x_adj,x_square]) (separate_x h.symm) hr
  have hl : (ev ψ (ladder i true * pauliX j)).re = (ev ψ (ladder i false * pauliX j)).re := by
    rw [← Complex.conj_re (ev ψ _),← ev_adjoint,conjTranspose_mul,x_adj,ladder_adj,(separate_x h.symm _).eq]
    rfl
  change (ev ψ ((ladder i false + ladder i true) * pauliX j)).re ≤ _
  rw [Matrix.add_mul,ev_add,Complex.add_re,hl]
  linarith only [he]

theorem y_debit (ψ : Wave X) (h : i ≠ j) (hr : 0 < r) :
    obs ψ .y .y i j ≤ point ψ (.z r r⁻¹) i := by
  have he := edge_debit ψ (A := skewY j) i (by rw [y_adj,neg_mul,y_square,neg_neg]) (separate_y h.symm) hr
  have hl : (ev ψ (ladder i true * skewY j)).re = -(ev ψ (ladder i false * skewY j)).re := by
    rw [← Complex.conj_re (ev ψ _),← ev_adjoint,conjTranspose_mul,y_adj,ladder_adj,neg_mul,
      (separate_y h.symm _).eq,ev_neg,Complex.neg_re]
    rfl
  change (ev ψ ((ladder i false - ladder i true) * skewY j)).re ≤ _
  rw [Matrix.sub_mul,ev_sub,Complex.sub_re,hl]
  linarith only [he]

theorem z_debit (ψ : Wave X) (a b : ℝ) (i j : X) :
    2 * obs ψ (.z a b) (.z a b) i j ≤ point ψ (.z (a^2) (b^2)) i + point ψ (.z (a^2) (b^2)) j := by
  let D := Probe.z a b
  have hs (k : X) : (D.atSite k)ᴴ = D.atSite k := by
    simp only [D,Probe.atSite,conjTranspose_add,conjTranspose_smul,conjTranspose_one,hop_adj,
      Complex.star_def,Complex.conj_ofReal]
  have hh (k : X) : D.atSite k * D.atSite k = (Probe.z (a^2) (b^2)).atSite k := by
    simp only [D,Probe.atSite,Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,
      one_mul,mul_one,number_square]
    push_cast
    module
  have he := charge ψ (D.atSite i) (D.atSite j) (show (0:ℝ) < 1 by norm_num)
  rw [hs,hs,hh,hh,one_mul,inv_one,one_mul] at he
  exact he

end XY.Square.Bath
