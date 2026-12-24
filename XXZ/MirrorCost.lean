module

public import XXZ.ReflectSpin

/-!
# Reflection of centered bond energies and local magnetizations
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Mirror


open Matrix

variable {X I : Type} [Fintype X] [Fintype I]
def px (ψ : Wave X) (x : X) := (ev ψ (ladder x true)).re
def qz (ψ : Wave X) (x : X) := (ev ψ (spinZ x)).re
def bare (t K : ℝ) (ψ : Wave X) (x y : X) :=
  -2*t*(ev ψ (hop x y)).re + K*(ev ψ (spinZ x * spinZ y)).re
def fee (t K : ℝ) (ψ : Wave X) (x y : X) :=
  t*(px ψ x - px ψ y)^2 + K/2*(qz ψ x + qz ψ y)^2
def phase (z : ℂ) (ψ : Wave X) (x : X) := (z * ev ψ (ladder x true)).re
def levy (z : ℂ) (t K : ℝ) (ψ : Wave X) (x y : X) :=
  t*(phase z ψ x - phase z ψ y)^2 + K/2*(qz ψ x + qz ψ y)^2
def cost (z : ℂ) (t K : ℝ) (ψ : Wave X) (x y : X) := bare t K ψ x y - levy z t K ψ x y

theorem bare_comm (t K : ℝ) (ψ : Wave X) (x y : X) : bare t K ψ x y = bare t K ψ y x := by
  have a := ev_adjoint ψ (hop x y)
  have b := ev_adjoint ψ (spinZ x * spinZ y)
  rw [hop_adj] at a
  rw [conjTranspose_mul,spin_adjoint,spin_adjoint] at b
  simp only [bare,a,b,Complex.conj_re]

theorem cost_comm (z : ℂ) (t K : ℝ) (ψ : Wave X) (x y : X) : cost z t K ψ x y = cost z t K ψ y x := by
  rw [cost,cost,bare_comm t K ψ x y]
  unfold levy
  ring

namespace Cut

variable (d : Cut X I)

def first (ψ : Wave X) := d.unpack (left (d.pack ψ))
def second (ψ : Wave X) := d.unpack (right (d.pack ψ))

omit [Fintype X] in
@[simp] theorem pack_first (ψ : Wave X) : d.pack (d.first ψ) = left (d.pack ψ) := by simp [first]
omit [Fintype X] in
@[simp] theorem pack_second (ψ : Wave X) : d.pack (d.second ψ) = right (d.pack ψ) := by simp [second]

theorem first_mass (ψ : Wave X) : mass (d.first ψ) = mass ψ := by
  rw [d.mass_pack,d.mass_pack,pack_first,cross_left]

theorem second_mass (ψ : Wave X) : mass (d.second ψ) = mass ψ := by
  rw [d.mass_pack,d.mass_pack,pack_second,cross_right]

theorem px_l (ψ : Wave X) (i : I) : px ψ (d.l i) = cross (d.pack ψ) (ladder i true) 1 :=
  (d.act_l i true).ev ψ
theorem px_r (ψ : Wave X) (i : I) : px ψ (d.r i) = cross (d.pack ψ) 1 (ladder i true) := by
  rw [px,← Complex.conj_re (ev ψ _),← ev_adjoint,ladder_adj]
  exact (d.act_r i false).ev ψ

theorem phase_l (ψ : Wave X) (i : I) (z : ℂ) :
    phase z ψ (d.l i) = cross (d.pack ψ) (z • ladder i true) 1 := by
  rw [phase,ev,d.pairing,(d.act_l i true) ψ]
  simp only [cross,smul_mul,trace_smul,smul_eq_mul]

theorem phase_r (ψ : Wave X) (i : I) (z : ℂ) :
    phase z ψ (d.r i) = cross (d.pack ψ) 1 (z • ladder i true) := by
  rw [phase,← Complex.conj_re (z * _),map_mul,← ev_adjoint,ladder_adj]
  change (conj z * ev ψ (ladder (d.r i) false)).re = _
  rw [ev,d.pairing,(d.act_r i false) ψ]
  simp only [cross,conjTranspose_smul,Complex.star_def,Matrix.mul_smul,smul_mul,trace_smul,
    smul_eq_mul,Bool.not_false]

theorem both (P : Op I) (z : ℂ) (hz : z * conj z = 1) (A : Op I) :
    cross P (z • A) (z • A) = cross P A A := by
  simp only [cross,conjTranspose_smul,Complex.star_def,smul_mul,Matrix.mul_smul,smul_smul,
    show conj z * z = 1 from (mul_comm _ _).trans hz,one_smul]

theorem qz_l (ψ : Wave X) (i : I) : qz ψ (d.l i) = cross (d.pack ψ) (spinZ i) 1 :=
  (d.act_zl i).ev ψ
theorem qz_r (ψ : Wave X) (i : I) : qz ψ (d.r i) = -cross (d.pack ψ) 1 (spinZ i) := by
  rw [qz,(d.act_zr i).ev]
  simp only [cross,conjTranspose_neg,Matrix.mul_neg,Matrix.neg_mul,trace_neg,Complex.neg_re]

theorem crossing (t K : ℝ) (ψ : Wave X) (i : I) :
    bare t K ψ (d.l i) (d.r i) =
      -2*t*cross (d.pack ψ) (ladder i true) (ladder i true) -
        K*cross (d.pack ψ) (spinZ i) (spinZ i) := by
  have he := ((d.act_l i true).mul (d.act_r i false)).ev ψ
  have hg := ((d.act_zl i).mul (d.act_zr i)).ev ψ
  simp only [one_mul,mul_one,Bool.not_false] at he hg
  rw [bare,hop,he,hg]
  simp only [cross,conjTranspose_neg,Matrix.mul_neg,Matrix.neg_mul,trace_neg,Complex.neg_re]
  ring

theorem through {z : ℂ} (hz : z * conj z = 1) {t K : ℝ} (ht : 0 ≤ t) (hk : 0 ≤ K) (ψ : Wave X) (hm : mass ψ = 1)
    (i : I) : cost z t K (d.first ψ) (d.l i) (d.r i) +
        cost z t K (d.second ψ) (d.l i) (d.r i) ≤ 2 * cost z t K ψ (d.l i) (d.r i) ∧
      bare t K (d.first ψ) (d.l i) (d.r i) + bare t K (d.second ψ) (d.l i) (d.r i) ≤
        2 * cost z t K ψ (d.l i) (d.r i) := by
  rw [d.mass_pack ψ] at hm
  have h := mul_le_mul_of_nonneg_left
    (reflected_bound _ hm (z • ladder i true) (z • ladder i true)) ht
  rw [both _ _ hz,both _ _ hz,both _ _ hz] at h
  have k := mul_le_mul_of_nonneg_left (reflected_bound _ hm (spinZ i) (spinZ i)) hk
  simp only [cost,d.crossing,levy,d.phase_l,d.phase_r,d.qz_l,d.qz_r,pack_first,pack_second,
    cross_left',cross_right',cross_left,cross_right,sub_self,add_neg_cancel,ne_eq,
    OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,add_zero,sub_zero]
  constructor <;> linarith

theorem act_hr' {i j : I} (h : i ≠ j) (ψ : Wave X) :
    (ev ψ (hop (d.r i) (d.r j))).re = cross (d.pack ψ) 1 (hop i j) := by
  rw [← Complex.conj_re (ev ψ _),← ev_adjoint,hop_adj]
  exact (d.act_hr h.symm).ev ψ

theorem inside (z : ℂ) (t K : ℝ) (ψ : Wave X) {i j : I} (h : i ≠ j) :
    bare t K (d.first ψ) (d.l i) (d.l j) = bare t K ψ (d.l i) (d.l j) ∧
    bare t K (d.first ψ) (d.r i) (d.r j) = bare t K ψ (d.l i) (d.l j) ∧
    bare t K (d.second ψ) (d.l i) (d.l j) = bare t K ψ (d.r i) (d.r j) ∧
    bare t K (d.second ψ) (d.r i) (d.r j) = bare t K ψ (d.r i) (d.r j) ∧
    cost z t K (d.first ψ) (d.l i) (d.l j) = cost z t K ψ (d.l i) (d.l j) ∧
    cost z t K (d.first ψ) (d.r i) (d.r j) = cost z t K ψ (d.l i) (d.l j) ∧
    cost z t K (d.second ψ) (d.l i) (d.l j) = cost z t K ψ (d.r i) (d.r j) ∧
    cost z t K (d.second ψ) (d.r i) (d.r j) = cost z t K ψ (d.r i) (d.r j) := by
  simp only [cost,bare,levy,(d.act_hl i j).ev,d.act_hr' h,(d.act_zzl i j).ev,(d.act_zzr i j).ev,
    d.phase_l,d.phase_r,d.qz_l,d.qz_r,pack_first,pack_second,cross_left',cross_right',cross_left,
    cross_right]
  constructor <;> repeat' first | constructor | ring

end Cut

end XY.Square.Mirror
