module

public import XXZ.Produces

/-!
# Local factorizations for the diagonal and centered last factor
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Upper


open Matrix

variable {X : Type} [Fintype X] {s : Finset X} {i : X}

def triple (i : X) (p q r : ℝ) : Op X :=
  (1 + (p:ℂ) • signed i false) * (1 + (q:ℂ) • signed i true) * (1 + (r:ℂ) • signed i false)

theorem triple_path (hi : i ∈ s) {p q r c : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 2)
    (hq : q ∈ Set.Icc (0:ℝ) 2) (hr : r ∈ Set.Icc (0:ℝ) 2)
    (hc : |c| ≤ 10) (h₀ : c ≠ 0) :
    Produces s 3 ((c:ℂ) • triple i p q r) := by
  have h : ‖(1:ℂ)‖ ≤ 10 := by norm_num
  have hu : ‖(c:ℂ)‖ ≤ 10 := by simpa using hc
  have hv := ((path_ladder hi false hp hu (Complex.ofReal_ne_zero.mpr h₀)).mul
    (path_ladder hi true hq h one_ne_zero)).mul (path_ladder hi false hr h one_ne_zero)
  simpa only [triple,one_smul,Matrix.smul_mul] using hv

theorem triple_eq (i : X) (p q r : ℝ) :
    triple i p q r = ((1-p*q:ℝ):ℂ) • (1 : Op X) +
    ((p*q-q*r:ℝ):ℂ) • hop i i + ((p+r-p*q*r:ℝ):ℂ) • ladder i false -
    (q:ℂ) • ladder i true := by
  have he : ladder i false * ladder i true = 1-hop i i :=
    eq_sub_of_add_eq (anti_commute i)
  have hv : hop i i * ladder i false = 0 := by rw [hop,mul_assoc,ladder_nilpotent,mul_zero]
  have hw : ladder i true * ladder i false = hop i i := rfl
  simp only [triple,signed,Bool.false_eq_true,ite_false,ite_true,add_mul,mul_add,one_mul,mul_one,Matrix.smul_mul,
    Matrix.mul_smul,mul_neg,neg_mul,he,sub_mul,hv,hw,ladder_nilpotent,sub_zero,smul_zero,
    Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_mul]
  module

theorem skew_path (hi : i ∈ s) : Produces s 3 (skew i) := by
  have he := triple_path hi (p := 1) (q := 1) (r := 1) (c := 1)
    (by constructor <;> norm_num) (by constructor <;> norm_num) (by constructor <;> norm_num)
    (by norm_num) one_ne_zero
  norm_num [triple_eq,skew_eq] at he ⊢
  exact he

theorem weight_path (hi : i ∈ s) : Produces s 6 (1 + (3:ℂ) • hop i i) := by
  have he := triple_path hi (p := 1/2) (q := 2) (r := 1/2) (c := -2)
    (by constructor <;> norm_num) (by constructor <;> norm_num) (by constructor <;> norm_num)
    (by norm_num) (by norm_num)
  convert he.mul (skew_path hi) using 1
  symm
  rw [triple_eq,skew_eq]
  have hu : ladder i false * ladder i true = 1-hop i i := eq_sub_of_add_eq (anti_commute i)
  have hv : ladder i true * ladder i false = hop i i := rfl
  norm_num
  simp only [Matrix.smul_mul,mul_sub,sub_mul,ladder_nilpotent,hu,hv]
  module

def splitOp (i : X) (a e : ℝ) :=
  (e:ℂ) • (hop i i - (a:ℂ) • (1 : Op X)) + skew i

theorem split_path (hi : i ∈ s) {a e : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) (he : e = 1 ∨ e = -1) :
    Produces s 3 (splitOp i a e) := by
  let c := Real.sqrt (1-a+a^2)
  have hs : c^2 = 1-a+a^2 := Real.sq_sqrt (by nlinarith [ha.2])
  have hp : 0 ≤ c := Real.sqrt_nonneg _
  have hu : c ≤ 1 := by nlinarith [ha.1,ha.2]
  have hc : 1/2 ≤ c := by nlinarith [sq_nonneg (a-1/2)]
  have h₀ : 0 < c := by linarith
  have h₁ : a ≤ c := by nlinarith [ha.2]
  have h₂ : 1-a ≤ c := by nlinarith [ha.1]
  let p := c+e*a
  let q := 1/c
  let r := c-e*(1-a)
  have h₃ : p ∈ Set.Icc (0:ℝ) 2 := by
    unfold p
    rcases he with rfl|rfl <;> constructor <;> linarith [ha.1,ha.2]
  have h₄ : q ∈ Set.Icc (0:ℝ) 2 := by
    exact ⟨by unfold q; positivity,(div_le_iff₀ h₀).mpr (by linarith)⟩
  have h₅ : r ∈ Set.Icc (0:ℝ) 2 := by
    unfold r
    rcases he with rfl|rfl <;> constructor <;> linarith [ha.1,ha.2]
  have h₆ := triple_path hi h₃ h₄ h₅ (c := c) (by rw [abs_of_pos h₀]; linarith) h₀.ne'
  have hx : c * (1-p*q) = -e*a := by unfold p q; field_simp; ring
  have hy : c * (p*q-q*r) = e := by unfold p q r; field_simp; ring
  have hz : c * (p+r-p*q*r) = 1 := by
    unfold p q r
    field_simp
    rcases he with rfl|rfl <;> linarith only [hs]
  have hw : c * q = 1 := by unfold q; field_simp
  rw [triple_eq,smul_sub,smul_add,smul_add,smul_smul,smul_smul,smul_smul,smul_smul,
    ← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_mul,← Complex.ofReal_mul,
    hx,hy,hz,hw,Complex.ofReal_one,one_smul,one_smul] at h₆
  convert h₆ using 1
  rw [splitOp,skew_eq,Complex.ofReal_mul,Complex.ofReal_neg]
  module

end XY.Square.Upper
