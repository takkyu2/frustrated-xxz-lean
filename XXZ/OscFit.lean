module

public import XXZ.FitGround

/-!
# Uniform one-site oscillation bound, including arbitrarily large fitted windows
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Selection

open Switch XY.Square.Dynamic Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {X : Type} [Fintype X] {L : ℕ} {m n : Table (Site L)} {ω η : State}
  {t K μ h E δ : ℝ} {S : Finset (Word Cell)} {ψ : Wave (Site L)}

def Small (F : Config X → ℝ) (ε : ℝ) :=
  ∀ (i : X) (σ τ : Config X), (∀ j, j ≠ i → σ j = τ j) → |F σ - F τ| ≤ ε

def load (S : Finset (Word Cell)) := 4 * ∑ w ∈ S, ((sites w).card : ℝ)

theorem load_nn (S : Finset (Word Cell)) : 0 ≤ load S := by unfold load; positivity

theorem tally_small (L : ℕ) (w : Word Cell) :
    Small (tally L w) ((sites w).card : ℝ) := by
  intro i σ τ he
  let s := (sites w).image (fun y => i - project L y)
  calc
    _ ≤ ∑ x : Site L, (if x ∈ s then (1:ℝ) else 0) := by
      unfold tally
      rw [← sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ?_)
      by_cases hx : x ∈ s
      · unfold Switch.select
        rw [ite_eq_left hx]
        split_ifs <;> norm_num
      have hq (z) (hz : z ∈ w) : σ (shiftMap L x z.1) = τ (shiftMap L x z.1) := by
        apply he
        exact fun hh => hx (mem_image.mpr ⟨_,mem_sites hz,sub_eq_of_eq_add hh.symm⟩)
      have hf : Fits σ (relabel (shiftMap L x) w) ↔ Fits τ (relabel (shiftMap L x) w) := by
        rw [fits_map,fits_map]
        exact forall_congr' fun z => forall_congr' fun hz => by simp only [Function.comp,hq _ hz]
      simp only [Switch.select,hf,hx,ite_false,sub_self,abs_zero,le_rfl]
    _ = (s.card : ℝ) := by simp
    _ ≤ _ := Nat.cast_le.mpr card_image_le

theorem slope_bound (hw : Local ω) (hm : m ∈ ensembles (Site L)) (hd : 0 ≤ δ)
    (w : Word Cell) : |slopeAt δ ω (image m) w| ≤ 4 * δ := by
  have hx : ‖image m (cyl w)‖ ≤ 1 := ensemble_bound (central_mem hm) _
  have ha := (Complex.abs_re_le_norm _).trans hx
  have hb := (Complex.abs_re_le_norm _).trans (hw.bound (cyl w))
  rw [slopeAt,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ 2*δ)]
  exact (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add ha hb))
    (by positivity : 0 ≤ 2*δ)).trans_eq (by ring)

theorem cost_small (hw : Local ω) (hm : m ∈ ensembles (Site L)) (hd : 0 ≤ δ)
    (S : Finset (Word Cell)) (r : ℝ) :
    Small (fun σ => cost δ S ω (image m) L σ - r) (δ * load S) := by
  intro i σ τ he
  rw [sub_sub_sub_cancel_right,cost,cost,← sum_sub_distrib,load,← mul_assoc,mul_comm δ,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun w _ => ?_)
  rw [← mul_sub,abs_mul]
  exact mul_le_mul (slope_bound hw hm hd w) (tally_small _ _ _ _ _ he) (abs_nonneg _) (by positivity)

end XY.Square.Selection
