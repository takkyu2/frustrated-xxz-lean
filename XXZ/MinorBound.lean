module

public import XXZ.Second

/-!
# The disk maximum principle supplies the power of the damping parameter
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Disk

open Finset Metric

theorem disk_bound {p q : ℂ → ℂ} {C : ℝ} (hp : Differentiable ℂ p) (hq : Differentiable ℂ q)
    (hn : ∀ z, ‖z‖ ≤ 1 → q z ≠ 0) (hb : ∀ z, ‖z‖ = 1 → ‖p z‖ ≤ C * ‖q z‖)
    {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖p z‖ ≤ C * ‖q z‖ := by
  have hd : DifferentiableOn ℂ (fun w => p w / q w) (closure (ball 0 1)) := by
    apply hp.differentiableOn.div hq.differentiableOn
    intro w hw
    apply hn
    simpa [closure_ball _ one_ne_zero] using hw
  have hs : ∀ w ∈ frontier (ball (0:ℂ) 1), ‖p w / q w‖ ≤ C := by
    intro w hw
    have he : ‖w‖ = 1 := by simpa [frontier_ball _ one_ne_zero] using hw
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (hn w he.le))]
    exact hb w he
  have he := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hd.diffContOnCl hs
    (z := z) (by simpa [closure_ball _ one_ne_zero] using hz)
  rwa [norm_div,div_le_iff₀ (norm_pos_iff.mpr (hn z hz))] at he

variable {X : Type} [Fintype X] [DecidableEq X]

def cross (P Q : Op X) (i j : Config X) (A : Op X) :=
  minor (P * (A * Q)) i j i j

omit [DecidableEq X] in
theorem continuous_cross (P Q : Op X) (i j : Config X) :
    Continuous (cross P Q i j) := by
  unfold cross minor
  fun_prop

theorem cross_bound (P Q : Op X) (i j : Config X) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : Op X), Stable A → IsUnit A → ∀ n z, ‖z‖ ≤ 1 →
      ‖cross P Q i j (slices A n z)‖ ≤ ‖z‖^n * (C * ‖corner (slices A n z)‖^2) := by
  have hc (c : ℂ) (A : Op X) : cross P Q i j (c • A) = c^2 * cross P Q i j A := by
    simp [cross,minor]
    ring
  obtain ⟨C,hc',h⟩ := relative_bound _ (continuous_cross P Q i j) hc
  refine ⟨C,hc',?_⟩
  intro A ha hu n
  let p (z : ℂ) := ∑ s, ∑ t, P i s * P j t * stripped A Q i j n s t z
  have hp : Differentiable ℂ p := by
    have := diff_stripped A Q i j n
    unfold p
    fun_prop
  have he (z : ℂ) : cross P Q i j (slices A n z) = z^n * p z := by
    rw [cross,left_minor]
    simp only [factor_stripped,p,mul_sum]
    refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
    ring
  let q (z : ℂ) := corner (slices A n z) ^ 2
  have hq : Differentiable ℂ q := (diff_slice _ _ _ _).pow _
  have hn (z : ℂ) (hz : ‖z‖ ≤ 1) : q z ≠ 0 := pow_ne_zero _ (slice_nz ha hu n hz).corner_ne
  have hb (z : ℂ) (hz : ‖z‖ = 1) : ‖p z‖ ≤ C * ‖q z‖ := by
    have h₀ := h _ (slice_nz ha hu n hz.le)
    rw [he,norm_mul,norm_pow,hz,one_pow,one_mul] at h₀
    simpa only [q,norm_pow] using h₀
  intro z hz
  rw [he,norm_mul,norm_pow]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa [q,norm_pow] using disk_bound hp hq hn hb hz

end XY.Square.Disk
