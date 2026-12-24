module

public import Mathlib

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

/-- Bilinear reflection form across a single cut where both shifts act along the cut;
the signed diagonal coefficient is -g in Marshall transverse coordinates and +g in unstaggered longitudinal coordinates. -/
def cutForm {ι : Type} [Fintype ι] (T : Equiv.Perm ι) (s : ℝ)
    (u v : ι → ℝ) : ℝ :=
  ∑ i, u i * (v i + s * (v (T i) + v (T.symm i)))

/-- Fourier symbol expressed in coordinates centered at the Néel wavevector. -/
def laplacian (g c k₁ k₂ : ℝ) :=
  4 * c * (1 - (Real.cos k₁ + Real.cos k₂) / 2 - g * (1 - Real.cos k₁ * Real.cos k₂))

variable {ι : Type} [Fintype ι]

/-- Local factorization of the reflection cut form, valid up to and including the singular endpoint 2g = 1. -/
theorem cut_split (T : Equiv.Perm ι) (g : ℝ) (s : ℝ) (hs : s*s=1)
    (u v : ι → ℝ) :
    cutForm T (s*g) u v =
      (1-2*g) * (∑ i, u i * v i) +
      g * ∑ i, (u i + s * u (T i)) * (v i + s * v (T i)) := by
  have e := Equiv.sum_comp T (fun i => u i * v i)
  have f := Equiv.sum_comp T (fun i => u i * v (T.symm i))
  simp only [Equiv.symm_apply_apply] at f
  have aux (i : ι) :
      (u i + s * u (T i)) * (v i + s * v (T i)) =
        u i*v i + s*(u i*v (T i)) + s*(u (T i)*v i) + u (T i)*v (T i) := by
    linear_combination (u (T i)*v (T i)) * hs
  rw [show (∑ i, (u i + s * u (T i)) * (v i + s * v (T i))) = _ from
    Finset.sum_congr rfl (fun i _ => aux i)]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,e,f]
  have term (i : ι) : u i * (v i + s*g * (v (T i) + v (T.symm i))) =
      u i*v i + (s*g) * (u i*v (T i)) + (s*g) * (u i*v (T.symm i)) := by ring
  simp only [cutForm,term,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem cut_bound (T : Equiv.Perm ι) {g s : ℝ} (hg : 0 ≤ g) (hs : s*s=1)
    (u : ι → ℝ) :
    (1-2*g) * (∑ i, (u i)^2) ≤ cutForm T (s*g) u u := by
  rw [cut_split T g s hs]
  simp only [sq]
  exact le_add_of_nonneg_right (mul_nonneg hg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _))

theorem cut_conjugate (T : Equiv.Perm ι) (g : ℝ)
    (χ : ι → ℝ) (hχ : ∀ i, χ i * χ i = 1) (ht : ∀ i, χ (T i) = -χ i)
    (u v : ι → ℝ) :
    cutForm T g (fun i => χ i * u i) (fun i => χ i * v i) = cutForm T (-g) u v := by
  refine Finset.sum_congr rfl fun i _ => ?_
  have hi := ht (T.symm i)
  rw [Equiv.apply_symm_apply] at hi
  dsimp only
  rw [ht,show χ (T.symm i) = -χ i by linarith]
  linear_combination (u i * (v i - g*(v (T i) + v (T.symm i)))) * hχ i

theorem laplacian_split (g c k₁ k₂ : ℝ) :
    laplacian g c k₁ k₂ =
      4*c*((1-2*g)*(1-(Real.cos k₁ + Real.cos k₂)/2) +
        g*(1-Real.cos k₁)*(1-Real.cos k₂)) := by
  unfold laplacian
  ring

theorem laplacian_bound {g c : ℝ} (hg : 0 ≤ g) (hc : 0 ≤ c) (k₁ k₂ : ℝ) :
    4*c*(1-2*g)*(1-(Real.cos k₁ + Real.cos k₂)/2) ≤ laplacian g c k₁ k₂ := by
  rw [laplacian_split, mul_assoc]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
    (mul_nonneg (mul_nonneg hg (sub_nonneg.mpr (Real.cos_le_one _)))
      (sub_nonneg.mpr (Real.cos_le_one _)))) (by positivity)

end FrustratedXXZ
