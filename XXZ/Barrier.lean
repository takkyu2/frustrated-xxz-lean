module

public import XXZ.StepLaw

/-!
# A quadratic barrier for the instantaneous growth rate
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {A B : Op X} {a b : ℝ} {d e : ℕ}


def above (A : Op X) (k : ℝ) := herm A - k • (1:Op X)

theorem square_barrier (A V : Op X) (k l : ℝ) :
    Aᴴ * above A k + (V - l • (1:Op X)) + above A k * A - (2*k+1) • above A k =
      (2:ℝ) • ((above A k)ᴴ * above A k) - drift A + V + (k-l) • (1:Op X) := by
  have hh : (above A k)ᴴ = above A k := by
    simp [above,conjTranspose_smul,(herm_h _).eq]
  rw [hh,show Aᴴ = (2:ℝ) • herm A - A by unfold herm; module]
  simp only [above,drift,adOp,sub_mul,mul_sub,Matrix.mul_smul,
    Matrix.smul_mul,mul_one,one_mul]
  module

theorem barrier_val (ψ : Wave X) (A V : Op X) (k l : ℝ) :
    (k-l)*mass ψ - val ψ (drift A) - ‖V‖ * mass ψ ≤
      val ψ (Aᴴ * above A k + (V - l • (1:Op X)) + above A k * A - (2*k+1) • above A k) := by
  rw [square_barrier,val_add,val_add,val_sub,val_scale,val_square,val_scale,val_one]
  have ht := val_norm ψ (-V)
  have he : val ψ (-V) = -val ψ V := by
    simpa using val_scale ψ (-1) V
  rw [he,norm_neg] at ht
  linarith [mass_nonneg (above A k *ᵥ ψ)]

variable {ι : Type} [TopologicalSpace ι] {F H : ι → ℝ → Op X} {G K : ι → Op X}

theorem First.carry (h : First F G) (h₀ : ∀ i, F i 0 = 1)
    {S : Set ι} (hs : IsCompact S) {δ : ℝ} (hd : 0 < δ)
    {Z : ℝ → Op X} (hz : Differentiable ℝ Z) (hc : Continuous (deriv Z))
    {u c : ι → ℝ} (hu : Continuous u) (hf : Continuous c)
    (hb : ∀ i ∈ S, ∀ ψ, δ * mass ψ ≤
        val ψ ((G i)ᴴ * Z (u i) + deriv Z (u i) + Z (u i) * G i - c i • Z (u i))) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ i ∈ S, ∀ ψ, 0 ≤ val ψ (Z (u i + -(1/2)*t)) →
      0 ≤ val (F i t *ᵥ ψ) (Z (u i + (1/2)*t)) := by
  have hh := ((h.adj.mul (First.shift hz hc hu (1/2))).mul h).sub
    ((First.shift hz hc hu (-(1/2))).factor hf)
  filter_upwards [hh.estimate hs hd,self_mem_nhdsWithin] with t ht hp i hi ψ hψ
  have he := ht i hi ψ
  simp only [h₀,mul_zero,add_zero,Real.exp_zero,one_smul,conjTranspose_one,one_mul,mul_one] at he
  have heq : (G i)ᴴ * Z (u i) + (1/2:ℝ) • deriv Z (u i) + Z (u i) * G i -
      (c i • Z (u i) + (-(1/2):ℝ) • deriv Z (u i)) =
        (G i)ᴴ * Z (u i) + deriv Z (u i) + Z (u i) * G i - c i • Z (u i) := by module
  rw [heq,val_sub] at he
  conv_rhs at he => rw [val_sub,val_post,val_scale]
  change 0 < t at hp
  linarith only [he,mul_nonneg (Real.exp_pos (c i*t)).le hψ,
    mul_le_mul_of_nonneg_left (hb i hi ψ) hp.le]

end XY.Square.Pulse
