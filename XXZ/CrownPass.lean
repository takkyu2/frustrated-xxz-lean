module

public import XXZ.CrownKernel

/-!
# Recovering the full thermal moment by time refinement
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Crown

open Walls Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator

variable {t K h β a c C ρ : ℝ} {L R : ℕ}

variable {σ τ : Config (Site L)} {e : Edge L}


variable {n : ℕ} [NeZero n] (ho : 2 ∣ L+3)

theorem moment_lower (ht : 0 < t) (hk : 2*t < K) (hp : 0 < β) (h : ℝ) (ho : 2 ∣ L+3) :
    moment t K 0 β L ≤ moment t K h β L := by
  apply le_of_tendsto_of_tendsto (tiled_limit ..) (tiled_limit ..)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  let _ : NeZero n := ⟨hn.ne'⟩
  rw [normalizer ho,tiled_twist ho]
  refine sum_le_sum fun u _ => ?_
  have hb : 0 < Disk.dt n * β := by unfold Disk.dt; positivity
  exact le_mul_of_one_le_right (weight_pos ht hk hb u).le (one_le_twist ho _ _)

def average (ho : 2 ∣ L+3) (t K h β : ℝ) (n : ℕ) [NeZero n] :=
  (∑ u : Story L n, weight t K (Disk.dt n * β) u * twist ho (β*h/2) u) /
    ∑ u : Story L n, weight t K (Disk.dt n * β) u

theorem average_limit (t K h β : ℝ) (m : ℕ) [NeZero m] :
    Tendsto (fun a : ℕ => average ho t K h β (m*(a+1))) atTop
      (𝓝 (moment t K h β L / moment t K 0 β L)) := by
  have hm : Tendsto (fun a : ℕ => m*(a+1)) atTop atTop :=
    tendsto_atTop_mono (fun a => show a ≤ m*(a+1) by
      nlinarith [NeZero.pos m]) tendsto_id
  have he := ((tiled_limit t K h β L).div (tiled_limit t K 0 β L) (moment_pos ..).ne').comp hm
  refine he.congr' (Eventually.of_forall fun a => ?_)
  simp only [Function.comp_apply,Pi.div_apply]
  rw [normalizer ho,tiled_twist ho]
  rfl

theorem ratio_bound (r : ℝ) (m : ℕ) [NeZero m]
    (he : ∀ᶠ a : ℕ in atTop, average ho t K h β (m*(a+1)) ≤ r) :
    moment t K h β L ≤ r * moment t K 0 β L :=
  (div_le_iff₀ (moment_pos ..)).mp (le_of_tendsto (average_limit ho _ _ _ _ m) he)

end XY.Square.Crown
