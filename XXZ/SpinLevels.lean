module

public import XXZ.ShiftBound

/-!
# The sum of any two distinct level costs is at least twice the applied field
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Disk

open NormedSpace
open scoped Matrix.Norms.Operator

variable {X : Type} [Fintype X] {A : Op X}

def testLeft (ha : A.IsHermitian) :=
  (ha.eigenvectorUnitary.val)ᴴ * ofX X
def testRight (ha : A.IsHermitian) :=
  toX X * ha.eigenvectorUnitary.val

theorem test_diag (ha : A.IsHermitian) (f : Config X → ℂ) :
    testLeft ha * (horiz (resolve ha f) * testRight ha) = Matrix.diagonal f := by
  let U : Op X := ha.eigenvectorUnitary
  have e : Uᴴ * U = 1 := ha.eigenvectorUnitary.property.1
  change Uᴴ * ofX X * (toX X * (U * Matrix.diagonal f * Uᴴ) * ofX X * (toX X * U)) = _
  simp only [mul_assoc]
  rw [← mul_assoc (ofX X) (toX X),x_right,one_mul,← mul_assoc Uᴴ U,e,one_mul,
    ← mul_assoc (ofX X) (toX X),x_right,one_mul,e,mul_one]

theorem cost_pair (ha : A.IsHermitian) (β : ℝ) {i j : Config X} (hij : i ≠ j) :
    ‖cross (testLeft ha) (testRight ha) i j (horiz (exp ((-(β:ℂ)) • A)))‖ =
    Real.exp (-β*(ha.eigenvalues i + ha.eigenvalues j)) := by
  rw [← Complex.ofReal_neg,resolve_exp ha,cross,minor,test_diag,Matrix.diagonal_apply_eq,
    Matrix.diagonal_apply_eq,Matrix.diagonal_apply_ne _ hij,zero_mul,sub_zero,← Complex.ofReal_mul,
    ← Real.exp_add,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,mul_add]

theorem cold_corner (ha : A.IsHermitian) (hn : ∀ i, 0 ≤ ha.eigenvalues i) :
    ∃ z : ℂ, Tendsto (fun β : ℝ => corner (horiz (exp ((-(β:ℂ)) • A)))) atTop (𝓝 z) := by
  let f (β : ℝ) (i : Config X) := (Real.exp (-β*ha.eigenvalues i):ℂ)
  let g (i : Config X) : ℂ := if ha.eigenvalues i = 0 then 1 else 0
  have he : Tendsto f atTop (𝓝 g) := by
    apply tendsto_pi_nhds.mpr
    intro i
    by_cases h : ha.eigenvalues i = 0
    · simp [f,g,h]
    have hs := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_mul_const ((hn i).lt_of_ne (Ne.symm h)))
    simpa only [Function.comp_def,id_eq,g,h,ite_false,neg_mul,f,Complex.ofReal_zero]
      using hs.ofReal
  have hc : Continuous (fun w => corner (horiz (resolve ha w))) := by
    unfold corner
    simp only [horiz_def,resolve]
    fun_prop
  refine ⟨corner (horiz (resolve ha g)),?_⟩
  simp only [← Complex.ofReal_neg,resolve_exp ha]
  exact (hc.tendsto _).comp he

theorem exp_rates {a b C : ℝ} {z : ℝ → ℂ} {w : ℂ} (ht : Tendsto z atTop (𝓝 w))
    (h : ∀ β : ℝ, 0 ≤ β → Real.exp (-β*a) ≤ Real.exp (-(2*β*b)) * (C * ‖z β‖^2)) :
    2*b ≤ a := by
  by_contra! hn
  have he := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.atTop_mul_const (sub_pos.mpr hn))
  have hh := he.mul ((ht.norm.pow 2).const_mul C)
  have hm : (1:ℝ) ≤ 0 * (C * ‖w‖^2) := by
    apply ge_of_tendsto hh
    filter_upwards [eventually_ge_atTop (0:ℝ)] with β hβ
    simp only [Function.comp_apply,id_eq]
    rw [show -(β * (2*b-a)) = β*a + -(2*β*b) by ring,Real.exp_add,mul_assoc]
    simpa only [← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero] using
      mul_le_mul_of_nonneg_left (h β hβ) (Real.exp_pos (β*a)).le
  norm_num at hm

variable {t K μ h E : ℝ} {L : ℕ} {ψ : Wave (Site L)}

theorem pair_gap (hg : FieldGround t K μ h E L ψ) (ht : 0 ≤ t) (hk : |K| ≤ 2*t) (hh : 0 ≤ h)
    {i j : Config (Site L)} (hij : i ≠ j) :
    2*h ≤ (gap_hermitian t K μ h E L).eigenvalues i + (gap_hermitian t K μ h E L).eigenvalues j := by
  let A := gap_hermitian t K μ h E L
  obtain ⟨C,_,hb⟩ := field_decay (testLeft A) (testRight A) i j ht hk hh μ E
  obtain ⟨w,hw⟩ := cold_corner A hg.nonneg
  apply exp_rates (C := C) hw
  intro β hβ
  rw [← cost_pair A β hij]
  exact hb β hβ

end XY.Square.Disk
