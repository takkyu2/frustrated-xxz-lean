module

public import XXZ.Vectors

/-!
# A diagonal estimate for approximately collinear columns
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Selection

open Switch XY.Square.Dynamic Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

open Real
variable {X ι κ : Type} [Fintype X] [Fintype ι] [Fintype κ]
variable {v : ι → Wave X} {σ τ : Config X} {m : Table X}

theorem inject_square {α β : Type} [Fintype β] (e : α ↪ β) (s : Finset α) (f : β → ℝ) :
    ∑ i ∈ s, (f (e i))^2 ≤ ∑ i, (f i)^2 := by
  rw [← sum_map s e (fun i => (f i)^2)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

omit [Fintype κ] in
theorem column_cross (v : ι → Wave X) (e : κ ↪ ι) (s : Finset κ)
    (f : κ → Config X) (τ : Config X) :
    ∑ i ∈ s, ‖v (e i) (f i)‖ * ‖v (e i) τ‖ ≤
      √(∑ i ∈ s, ‖v (e i) (f i)‖^2) * rad (family v) τ := by
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (sqrt_nonneg _))
  rw [rad,Diag.prob_family]
  exact sqrt_le_sqrt (inject_square e s (fun j => ‖v j τ‖))

omit [Fintype κ] in
theorem diagonal_dir (v : ι → Wave X) (e : κ ↪ ι) (s : Finset κ) (f : κ → Config X) :
    (∑ i ∈ s, ‖v (e i) (f i)‖)^2 ≤
      √(∑ i ∈ s, ‖v (e i) (f i)‖^2) * (∑ i ∈ s, rad (family v) (f i)) +
      ∑ i ∈ s, ∑ j ∈ s, fault (family v) (f i) (f j) := by
  let a i := ‖v (e i) (f i)‖
  let g i j := a i * ‖v (e i) (f j)‖ + fault (family v) (f i) (f j)
  have hh : 2 * (∑ i ∈ s, a i)^2 ≤ 2 * ∑ i ∈ s, ∑ j ∈ s, g i j := by
    have hx : (∑ i ∈ s, ∑ j ∈ s, g j i) = ∑ i ∈ s, ∑ j ∈ s, g i j := sum_comm
    rw [two_mul (∑ i ∈ s, ∑ j ∈ s, g i j)]
    conv => rhs; rhs; rw [← hx]
    simp only [pow_two,sum_mul,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => by
      rw [mul_comm (a j)]
      exact two_columns v (e i) (e j) (f i) (f j)
  refine (le_of_mul_le_mul_left hh (by norm_num : (0:ℝ)<2)).trans ?_
  simp only [g,sum_add_distrib,mul_sum]
  apply add_le_add_left
  rw [sum_comm]
  exact sum_le_sum fun i _ => column_cross _ _ _ _ _

theorem fault_sum (hm : m ∈ ensembles X) (T : Equiv.Perm (Config X)) :
    ∑ σ, fault m σ (T σ) ≤
      √(2*Switch.expect (Diag.prob m) (fun σ => Switch.deviation m σ (T σ))) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun σ => rad m (T σ))
    (fun σ => rad m σ * ang m σ (T σ))
  have he : (∑ σ, rad m (T σ)^2) = 1 :=
    (Equiv.sum_comp T (fun σ => rad m σ ^ 2)).trans (rad_sum hm)
  have hr := ensemble_family hm
  rw [he,sqrt_one,one_mul] at h
  simp only [mul_pow,rad_sq hr,ang_sq hr,mul_left_comm _ (2:ℝ),← mul_sum] at h
  exact (sum_congr rfl (fun σ _ => show fault m σ (T σ) =
    rad m (T σ) * (rad m σ * ang m σ (T σ)) by unfold fault; ring)).le.trans h

end XY.Square.Selection
