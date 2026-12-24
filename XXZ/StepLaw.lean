module

public import XXZ.Midpoint
public import XXZ.Quadratic

/-!
# One-step estimates for mass growth
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {ι : Type} [TopologicalSpace ι] {X : Type} [Fintype X]
  {F H : ι → ℝ → Op X} {G K : ι → Op X}

theorem val_double (ψ : Wave X) (A : Op X) : val ψ (Aᴴ + A) = 2 * val ψ (herm A) := by
  rw [herm,val_scale,add_comm A]
  ring

theorem exp_sq (x : ℝ) : Real.exp x ^ 2 = Real.exp (2*x) := by
  rw [sq,← Real.exp_add,two_mul]

variable {S : Set ι} {δ : ℝ}

theorem First.upper (h : First F G) (h₀ : ∀ i, F i 0 = 1) {a : ι → ℝ}
    (hs : IsCompact S) (ha : Continuous a) (hd : 0 < δ)
    (hu : ∀ i ∈ S, ∀ ψ, val ψ (herm (G i)) ≤ (a i - δ) * mass ψ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i ∈ S, ∀ ψ,
      mass (F i t *ᵥ ψ) ≤ Real.exp (a i*t)^2 * mass ψ := by
  have hh := ((First.const (continuous_const (y := (1:Op X)))).factor
    ((continuous_const (y := (2:ℝ))).mul ha)).sub (h.adj.mul h)
  filter_upwards [hh.estimate hs hd,self_mem_nhdsWithin] with t ht hp i hi ψ
  have he := ht i hi ψ
  simp only [h₀,Pi.mul_apply,mul_zero,Real.exp_zero,one_smul,conjTranspose_one,
    one_mul,mul_one,add_zero,val_sub,val_scale,val_one,val_square,val_double] at he
  change 0 < t at hp
  rw [exp_sq,← mul_assoc]
  linarith [mul_le_mul_of_nonneg_left (hu i hi ψ) hp.le,mul_nonneg
    (mul_pos hd hp).le (mass_nonneg ψ)]

theorem First.lower (h : First F G) (h₀ : ∀ i, F i 0 = 1)
    (k : ι → ℝ → Op X) {k' : ι → Op X} (hk : First k k')
    (hs : IsCompact S) (b : ℝ) (hd : 0 < δ)
    (hl : ∀ i ∈ S, ∀ ψ, (b + δ)*mass ψ + val ψ (k i 0) ≤ val ψ (herm (G i))) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i ∈ S, ∀ ψ, 0 ≤ val ψ (k i t) →
      Real.exp (b*t)^2 * mass ψ ≤ mass (F i t *ᵥ ψ) := by
  have hh := ((h.adj.mul h).sub ((First.const (continuous_const (y := (1:Op X)))).factor
    (continuous_const (y := 2*b)))).sub (hk.scale.mul
      (First.const (continuous_const (y := (2:ℝ) • (1:Op X)))))
  filter_upwards [hh.estimate hs hd,self_mem_nhdsWithin] with t ht hp i hi ψ hψ
  have he := ht i hi ψ
  simp only [h₀,mul_zero,Real.exp_zero,one_smul,conjTranspose_one,
    one_mul,mul_one,add_zero,zero_smul,Matrix.mul_smul,smul_zero,sub_zero,
    val_sub,val_scale,val_one,val_square,val_double] at he
  change 0 < t at hp
  rw [exp_sq,← mul_assoc]
  linarith [mul_le_mul_of_nonneg_left (hl i hi ψ) hp.le,mul_nonneg hp.le hψ,
    mul_nonneg (mul_pos hd hp).le (mass_nonneg ψ)]

end XY.Square.Pulse
