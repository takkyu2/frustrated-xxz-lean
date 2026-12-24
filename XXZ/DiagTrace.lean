module

public import XXZ.ToggleCols

/-!
# The low-energy diagonal trace is controlled by the norm of the collective ladder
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


theorem normalized (hv : ∑ i, mass (v i) = 1) : family v ∈ ensembles X :=
  family_normal _ (by rw [family_empty,hv,Complex.ofReal_one])

theorem br_abs (u v : Wave X) : |(br u v).re| ≤ √(mass u) * √(mass v) := by
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
  simp only [norm_mul,Complex.norm_conj]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

theorem move_ladder (u v : Wave X) (x : X) (b : Bool) :
    (br v (ladder x b *ᵥ u)).re =
      ∑ σ, if σ x = !b then (conj (u σ) * v (toggle x σ)).re else 0 := by
  rw [br_re_flip,br_adj,ladder_adj,br,Complex.re_sum]
  refine sum_congr rfl fun σ _ => ?_
  by_cases h : σ x = !b <;> simp [ladder_apply,toggle,h]

theorem sum_read (u : Wave X) (x : κ → X) (b : Bool) (v : κ → Wave X) :
    ∑ i, (br (v i) (ladder (x i) b *ᵥ u)).re =
      ∑ σ, ∑ i ∈ active x b σ, (conj (u σ) * v i (toggle (x i) σ)).re := by
  simp only [move_ladder,active,sum_filter]
  rw [sum_comm]

omit [Fintype ι] in
theorem trace_bound (u : Wave X) (v : ι → Wave X) (e : κ ↪ ι) (x : κ → X) (b : Bool) :
    |∑ i, (br (v (e i)) (ladder (x i) b *ᵥ u)).re| ≤ ∑ σ, ‖u σ‖ * traced v e x b σ := by
  rw [sum_read u x b (fun i => v (e i))]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun σ _ => ?_)
  rw [traced,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul,Complex.norm_conj])

def collective (x : κ → X) (b : Bool) := ∑ i, ladder (x i) b

theorem column_bound {u : Wave X} (hu : modulus u = u)
    (hm : m ∈ ensembles X) (x : κ → X) (b : Bool) :
    ∑ σ, ‖u σ‖ * columnSum m x b σ ≤ √(mass (collective x b *ᵥ u)) := by
  let w : Wave X := fun σ => rad m σ
  have hw : mass w = 1 := by
    simp only [mass,w,Complex.norm_real,Real.norm_eq_abs,sq_abs,rad_sum hm]
  have hr := br_abs w (collective x b *ᵥ u)
  rw [hw,sqrt_one,one_mul] at hr
  refine le_trans ?_ ((le_abs_self _).trans hr)
  rw [collective,Matrix.sum_mulVec,br_sum,Complex.re_sum,sum_read u x b (fun _ => w)]
  refine le_of_eq (sum_congr rfl fun σ _ => ?_)
  rw [columnSum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  change _ = (conj (u σ) * (rad m (toggle (x i) σ) : ℂ)).re
  have he : (‖u σ‖:ℂ) = u σ := congrFun hu σ
  conv => rhs; rw [← he,Complex.conj_ofReal,← Complex.ofReal_mul,Complex.ofReal_re]

theorem weighted_sqrt {u : Wave X} (hu : mass u = 1) (f : Config X → ℝ)
    (hf : ∀ σ, 0 ≤ f σ) :
    ∑ σ, ‖u σ‖ * √(f σ) ≤ √(∑ σ, f σ) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt univ (fun σ => ‖u σ‖) (fun σ => √(f σ))
  unfold mass at hu
  simpa only [sq_sqrt (hf _),hu,sqrt_one,one_mul] using h

theorem joint_sqrt {u : Wave X} (hu : mass u = 1) (f g : Config X → ℝ)
    (hf : ∀ σ, 0 ≤ f σ) (hg : ∀ σ, 0 ≤ g σ) (hs : ∑ σ, f σ ≤ 1) :
    ∑ σ, ‖u σ‖ * √(√(f σ) * g σ) ≤ √(∑ σ, ‖u σ‖ * g σ) := by
  have he := Real.sum_sqrt_mul_sqrt_le univ
    (fun σ => mul_nonneg (norm_nonneg (u σ)) (sqrt_nonneg (f σ)))
    (fun σ => mul_nonneg (norm_nonneg (u σ)) (hg σ))
  have hj : √(∑ σ, ‖u σ‖ * √(f σ)) ≤ 1 := by
    refine sqrt_le_one.mpr ((weighted_sqrt hu f hf).trans (sqrt_le_one.mpr hs))
  refine le_trans ?_ (he.trans (mul_le_of_le_one_left (sqrt_nonneg _) hj))
  refine le_of_eq (sum_congr rfl fun σ _ => ?_)
  rw [sqrt_mul (norm_nonneg _),sqrt_mul (norm_nonneg _),mul_mul_mul_comm,
    mul_self_sqrt (norm_nonneg _),sqrt_mul (sqrt_nonneg _)]

theorem diagonal_bound {u : Wave X} (hu : modulus u = u) (hn : mass u = 1)
    (hv : ∑ i, mass (v i) = 1) (e : κ ↪ ι) (x : κ → X) (b : Bool) :
    |∑ i, (br (v (e i)) (ladder (x i) b *ᵥ u)).re| ≤
     √(√(mass (collective x b *ᵥ u))) + √(∑ σ, faults (family v) x b σ) := by
  refine (trace_bound u v e x b).trans ((sum_le_sum (fun σ _ =>
    mul_le_mul_of_nonneg_left (trace_le v e x b σ) (norm_nonneg (u σ)))).trans ?_)
  simp only [mul_add,sum_add_distrib]
  exact add_le_add ((joint_sqrt hn _ _ (fun _ => sum_nonneg fun _ _ => sq_nonneg _)
      (fun _ => sum_nonneg fun _ _ => rad_nn ..) (diagonal_total v e x b hv)).trans
        (sqrt_le_sqrt (column_bound hu (normalized hv) x b)))
    (weighted_sqrt hn _ (fun _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => fault_nn ..))


end XY.Square.Selection
