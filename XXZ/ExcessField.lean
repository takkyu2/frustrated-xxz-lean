module

public import XXZ.RealFields

/-!
# Separating the minimum source from the excess longitudinal damping
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Profile

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {L : ℕ}
variable {t K μ E β h r s : ℝ} {f g u : Site L → ℝ}
variable {φ ψ : Wave (Site L)}


open Disk

theorem split (t K μ h E : ℝ) (f : Site L → ℝ) :
    gap t K μ f E = gapOp t K μ h E L - field (fun i => f i-h) := by
  have he : field (fun i => f i-h) = field f - (h:ℂ) • XY.transverse (Site L) := by
    rw [← constant_field]
    simp only [field,Complex.ofReal_sub,sub_smul,sum_sub_distrib]
  rw [he,gap,tilted,gapOp,fieldOp]
  abel

theorem basis_gen (β : ℝ) (f : X → ℝ) :
    Generates (changeBasis ((β:ℂ) • field f)) := by
  rw [field,smul_sum,basis_sum]
  refine Generates.sum _ fun i _ => ?_
  rw [pauliX,smul_smul,smul_add,basis_add]
  exact (destroy_gen _ (by simp)).add (create_gen _ (by simp))

theorem good (ht : 0 ≤ t) (hk : |K| ≤ 2*t) (μ E : ℝ) (f : Site L → ℝ) (hb : 0 ≤ β) :
    Upper.Good (Upper.kernel (gap t K μ f E) β) := by
  refine ⟨?_,isUnit_exp _⟩
  have he : (-(β:ℂ)) • gap t K μ f E =
      (-(β:ℂ)) • fieldOp t K μ 0 L + ((β:ℂ)*E) • (1:Op (Site L)) + (β:ℂ) • field f := by
    simp only [gap,tilted,fieldOp,Complex.ofReal_zero,zero_smul,sub_zero]
    module
  rw [Upper.kernel,basis_exp,he,basis_add,basis_add,basis_smul _ 1,basis_one]
  exact (((field_gen ht hk μ 0 hb _).add (scalar_gen _)).add (basis_gen β f)).exp

theorem horiz_gen (hb : 0 ≤ β) {f : X → ℝ} (hf : ∀ i, 0 ≤ f i) :
    Generates ((β:ℂ) • horiz (field f)) := by
  rw [field,map_sum,smul_sum]
  refine Generates.sum _ fun i _ => ?_
  rw [horiz_smul,pauliX,map_add,horiz_ladder,horiz_ladder,smul_smul,smul_add,smul_smul,
    smul_smul,← basis_smul,← basis_smul]
  exact (destroy_gen _ (by simpa using mul_nonneg hb (hf i))).add
    (create_gen _ (by simpa using mul_nonneg hb (hf i)))

theorem off_gen (ht : 0 ≤ t) (hk : |K| ≤ 2*t) (hb : 0 ≤ β) (hs : 0 ≤ s) :
    Generates (s • offset t K μ h E β L) := by
  have hx := field_gen ht hk μ 0 (mul_nonneg hs hb) L
  simp only [fieldOp,Complex.ofReal_zero,zero_smul,sub_zero,Complex.ofReal_mul,basis_smul,
    ← mul_neg,mul_smul] at hx
  rw [offset,smul_add,← Complex.coe_smul,← Complex.coe_smul s,basis_smul,smul_smul (s:ℂ) ((β:ℂ)*_)]
  exact hx.add (scalar_gen _)

theorem decay_compare (P Q : Op (Site L)) (i j : Config (Site L)) (μ E : ℝ)
    (ht : 0 ≤ t) (hk : |K| ≤ 2*t) (hh : 0 ≤ h) (hf : ∀ i, h ≤ f i) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ β : ℝ, 0 ≤ β →
      let A := horiz (exp ((-(β:ℂ)) • gap t K μ f E))
      ‖cross P Q i j A‖ ≤ Real.exp (-(2*β*h)) * (C * ‖corner A‖^2) := by
  obtain ⟨C,hc,hb⟩ := decay_bound P Q i j
  refine ⟨C,hc,?_⟩
  intro β hβ
  dsimp only
  have he : horiz ((-(β:ℂ)) • gap t K μ f E) =
      offset t K μ h E β L + (β:ℂ) • horiz (field (fun i => f i-h)) +
        decay (Site L) (2*β*h) := by
    rw [split t K μ h E f,smul_sub,map_sub,decompose,horiz_smul,neg_smul]
    abel
  rw [horiz_exp,he]
  apply hb _ _ _ (by positivity)
  intro s hs
  rw [smul_add,← Complex.coe_smul s ((β:ℂ) • _),smul_smul,← Complex.ofReal_mul]
  exact ((off_gen ht hk hβ hs).add (horiz_gen (mul_nonneg hs hβ)
    (fun i => sub_nonneg.mpr (hf i)))).exp

end XY.Square.Profile
