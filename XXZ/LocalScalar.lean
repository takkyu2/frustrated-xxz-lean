module

public import XXZ.WideComm

/-!
# The condensate scalar on locally approximable arrays of vectors
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Selection

open Switch XY.Square.Dynamic Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

open Pulse Expansion Real
variable {t K μ : ℝ} {η : State} {A B : Spot} {q : Box t K μ}
variable {X : Type} [Fintype X] {κ : Type} [Fintype κ] {ε C z : ℝ}

variable {a : Series t K μ η} {F : ℕ → Spot}

theorem mass_add_le (u v : Wave X) : mass (u+v) ≤ 2*(mass u + mass v) := by
  simp only [mass,Pi.add_apply,← sum_add_distrib,mul_sum]
  exact sum_le_sum fun σ _ => (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
    (by nlinarith only [sq_nonneg (‖u σ‖ - ‖v σ‖)])

theorem mass_sub_le (u v : Wave X) : mass (u-v) ≤ 2*(mass u + mass v) := by
  simpa [sub_eq_add_neg,mass] using mass_add_le u (-v)

theorem mass_cross (u : Wave X) (D P : Op X) :
    mass (D *ᵥ (P *ᵥ u)) ≤
      2*(‖adOp D P‖^2 * mass u + ‖P‖^2 * mass (D *ᵥ u)) := by
  have he : D *ᵥ (P *ᵥ u) = adOp D P *ᵥ u + P *ᵥ (D *ᵥ u) := by
    rw [adOp,sub_mulVec,← mulVec_mulVec,← mulVec_mulVec,sub_add_cancel]
  rw [he]
  exact (mass_add_le _ _).trans (mul_le_mul_of_nonneg_left
    (add_le_add (mass_bound _ _) (mass_bound _ _)) (by norm_num))

def ScalarAt (a : Series t K μ η) (v : Waves a) (z : ℝ) : Prop :=
  ∀ b, Tendsto (fun j => mass (shiftWide (a.p j.2).L j.1 b z *ᵥ v j.2)) iter (𝓝 0)

theorem fixed_scalar (a : Series t K μ η) (ha : Pulse.PatchOp A) (x : Cell)
    (hc : condensate η = z^2) (hz : (amplitude η).re = z) :
    ScalarAt a (fun i => located (a.p i) A x) z := by
  obtain ⟨c,_,h⟩ := patch_cost (t := t) (K := K) (μ := μ) ha
  intro b
  have hh := (((shift_commutes a ha b z x).pow 2).add ((a.scalar b hc hz).const_mul (c^2))).const_mul 2
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,add_zero,mul_zero] at hh
  refine squeeze_zero (fun i => mass_nonneg _) (fun i => ?_) hh
  refine (mass_cross _ _ _).trans (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num))
  · exact le_of_eq (by rw [(a.p i.2).unit,mul_one])
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (h _ _).1 2) (mass_nonneg _)

theorem mass_compare (D : Op X) (u v : Wave X) :
    mass (D *ᵥ u) ≤ 2*(mass (D *ᵥ v) + ‖D‖^2*mass (u-v)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (add_le_add_right (mass_bound (u-v) D) _) (by norm_num : (0:ℝ) ≤ 2))
  have he := mass_add_le (D *ᵥ v) (D *ᵥ (u-v))
  rw [mulVec_sub]
  rwa [mulVec_sub,add_sub_cancel] at he

theorem LocalSeq.scalar {v : Waves a} {x : Cell} (h : LocalSeq a x v)
    (hc : condensate η = z^2) (hz : (amplitude η).re = z) : ScalarAt a v z := by
  intro b
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hp : 0 < (1+|z|)^2 := by positivity
  obtain ⟨B,hb,hn⟩ := h.near (ε/4/(1+|z|)^2) (by positivity)
  filter_upwards [(fixed_scalar a hb x hc hz b).eventually
    (gt_mem_nhds (by positivity : 0 < ε/4)),iter_i.eventually hn] with j hu hv
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (mass_nonneg _)]
  refine (mass_compare _ _ (located (a.p j.2) B x)).trans_lt ?_
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
    (shift_norm (a.p j.2).L j.1 b z) 2) (mass_nonneg (v j.2 - located (a.p j.2) B x))
  exact lt_of_lt_of_eq (mul_lt_mul_of_pos_left
    (add_lt_add hu (hh.trans_lt ((lt_div_iff₀' hp).mp hv))) (by norm_num : (0:ℝ)<2))
    (by ring)

theorem ScalarAt.scale {v : Waves a} (h : ScalarAt a v z) {r : ℕ → ℝ}
    (hr : ∀ i, (r i)^2 ≤ C) : ScalarAt a (fun i => (r i:ℂ) • v i) z := by
  intro b
  have he := (h b).const_mul C
  rw [mul_zero] at he
  refine squeeze_zero (fun i => mass_nonneg _) (fun i => ?_) he
  rw [mulVec_smul,mass_smul,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  exact mul_le_mul_of_nonneg_right (hr _) (mass_nonneg _)


end XY.Square.Selection
