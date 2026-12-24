module

public import XXZ.Report

/-!
# Estimates of one-site and exchange matrix elements after the readout
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Selection

open Switch XY.Square.Dynamic Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

open Real Coins
variable {X κ : Type} [Fintype X] [Fintype κ]
variable {v : Option κ → Wave X} {n : ℕ}


def rate (κ : Type) [Fintype κ] (n : ℕ) := chargeRead κ n (fun _ => 1) + 1

theorem report_entry (hv : ∑ j, mass (v j) = 1) (n : ℕ) (σ τ : Config X) :
    |(Diag.entry (family (report n v)) σ τ).re - (Diag.entry (family v) σ τ).re| ≤
      rate κ n * fault (family v) σ τ := by
  have he := report_error v (n := n) (fun _ => 1) σ τ
  simp only [one_mul,mul_one,amp_one (signal_bound v σ),← Complex.re_sum,← Diag.entry_family] at he
  have hr := ensemble_family (normalized hv)
  rw [rate,add_mul,one_mul]
  exact (abs_sub_le ..).trans (add_le_add he ((abs_of_nonneg (leak_nn hr σ τ)).le.trans
    (leak_le hr _ _)))

theorem report_pair [DecidableEq X] (hv : ∑ j, mass (v j) = 1) (n : ℕ) (x y : X) :
    |pair (family (report n v)) x y - pair (family v) x y| ≤
      rate κ n * ∑ σ, fault (family v) σ (Diag.flip x y σ) := by
  have hr := ensemble_family (normalized hv)
  have hs := ensemble_family (normalized (report_unit n hv))
  have hp : 0 ≤ rate κ n := by unfold rate chargeRead; positivity
  by_cases hh : x = y
  · subst y
    rw [← Diag.mean_num hs,← Diag.mean_num hr,Diag.mean,Diag.mean,report_diag,sub_self,abs_zero]
    exact mul_nonneg hp (sum_nonneg fun _ _ => fault_nn ..)
  have hi : 2 * |pair (family (report n v)) x y - pair (family v) x y| ≤
      rate κ n * ∑ σ, fault (family v) σ (Diag.flip x y σ) := by
    rw [← abs_of_pos (by norm_num : (0:ℝ) < 2),← abs_mul,mul_sub,
      Diag.edge_identity hs hh,Diag.edge_identity hr hh,← sum_sub_distrib,mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ _ => ?_)
    split
    · rw [sub_self,abs_zero]; exact mul_nonneg hp (fault_nn ..)
    exact report_entry hv n _ _
  exact (le_mul_of_one_le_left (abs_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans hi

theorem report_joint (hv : ∑ j, mass (v j) = 1) (n : ℕ) (x y : X) :
    joint (family (report n v)) x y = joint (family v) x y := by
  rw [← Diag.mean_joint (ensemble_family (normalized (report_unit n hv))),
    ← Diag.mean_joint (ensemble_family (normalized hv)),Diag.mean,Diag.mean,report_diag]

theorem report_x (hv : ∑ j, mass (v j) = 1) (n : ℕ) (x : X) :
    |(moment (family (report n v)) (pauliX x)).re - (moment (family v) (pauliX x)).re| ≤
      rate κ n * ∑ σ, fault (family v) σ (flipPerm x σ) := by
  rw [moment_flip (ensemble_family (normalized (report_unit n hv))),
    moment_flip (ensemble_family (normalized hv)),← sum_sub_distrib,mul_sum]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum fun _ _ => report_entry hv n _ _)

theorem flip_cross (u w : Wave X) (hr : Upper.Plain u) (x : X) :
    (br (pauliX x *ᵥ u) w).re = ∑ σ, (u σ).re * (w (flipPerm x σ)).re := by
  rw [br_adj,x_adj,br,Complex.re_sum]
  apply sum_congr rfl
  intro σ _
  have he : (pauliX x *ᵥ w) σ = w (flipPerm x σ) := by
    rw [pauliX,add_mulVec,Pi.add_apply,ladder_apply,ladder_apply]
    change _ = w (toggle x σ)
    cases h : σ x <;> simp [toggle,h]
  rw [he,hr σ,Complex.mul_re,plain_im hr,zero_mul,sub_zero]

theorem report_cross (hn : 0 < n) (hr : Upper.Plain (v none)) (x : X) (j : κ) :
    |(∑ α : Outcome κ n, out (α j) * (ev (report n v α) (pauliX x)).re) -
      (br (pauliX x *ᵥ v none) (v (some j))).re| ≤
    (chargeRead κ n (fun α => out (α j)) + 1) * ∑ σ, fault (family v) σ (flipPerm x σ) := by
  rw [flip_cross _ _ hr]
  have he (w : Wave X) : (ev w (pauliX x)).re =
      ∑ σ, (conj (w σ) * w (flipPerm x σ)).re := by
    rw [ev,Complex.re_sum]
    apply sum_congr rfl
    intro σ _
    rw [pauliX,add_mulVec,Pi.add_apply,ladder_apply,ladder_apply]
    change _ = (conj (w σ) * w (toggle x σ)).re
    cases h : σ x <;> simp [toggle,h]
  simp only [he,mul_sum]
  rw [sum_comm,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro σ _
  have hh := report_error v (n := n) (fun α => out (α j)) σ (flipPerm x σ)
  rw [amp_mean (signal_bound v σ) hn] at hh
  rw [add_mul,one_mul]
  exact (abs_sub_le ..).trans (add_le_add hh (mark_estimate v none (some j) _ _))


end XY.Square.Selection
