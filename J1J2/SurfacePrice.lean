module

public import J1J2.SurfaceEdge

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix Finset

namespace Surface

variable {L : ℕ} {t K g : ℝ} {ω : State} {ψ : Wave (Site L)}

theorem axis (L : ℕ) (a : Bool) : block L (seamCost L (step a)) ≤ 2 / (L+3:ℝ) := by
  have ht := (le_abs_self _).trans (seamCost_change a 0 L)
  rwa [zero_add,origin,sub_zero] at ht

theorem diagonal (L : ℕ) (a : Bool) :
    block L (seamCost L (diagStep a)) ≤ 4 / (L+3:ℝ) := by
  rw [show 4 / (L+3:ℝ) = 2/(L+3:ℝ) + 2/(L+3:ℝ) by ring]
  have ht := axis L false
  cases a
  · have he := abs_le.mp (seamCost_change true (step false) L)
    change block L (seamCost L (step false + step true)) ≤ _
    linarith only [ht,he]
  · have he := abs_le.mp (seamCost_change true (step false - step true) L)
    rw [sub_add_cancel] at he
    change block L (seamCost L (step false - step true)) ≤ _
    linarith only [ht,he]

def price (t K g : ℝ) (L : ℕ) := (2*|t|+|K|)*(4+8*|g|)/((L:ℝ)+3)

theorem cost (h : Local ω) (t K g : ℝ) (L : ℕ) :
    |density t K g (approx ω L) - density t K g (mean L ω)| ≤ price t K g L := by
  have grid (a : Bool) := (edge_cost h L t K (step a)).trans
    (mul_le_mul_of_nonneg_left (axis L a) (show 0 ≤ 2*|t|+|K| by positivity))
  have cross (a : Bool) := (edge_cost h L (-t) K (diagStep a)).trans
    (mul_le_mul_of_nonneg_left (diagonal L a) (show 0 ≤ 2*|-t|+|K| by positivity))
  simp only [abs_neg] at cross
  rw [density,density,add_sub_add_comm,← mul_sub,← sum_sub_distrib,← sum_sub_distrib]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  refine (add_le_add ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun a _ => grid a))
    (mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs ..).trans (sum_le_sum fun a _ => cross a))
      (abs_nonneg g))).trans_eq ?_
  simp only [price,Fintype.sum_bool]
  ring

/-- The seam error holds in both directions and for every side length.
No sign condition or uniqueness of a finite ground vector is used. -/
theorem two_sided (t K g : ℝ) (L : ℕ) :
    |boxMin t K g L - bulkEnergy t K g| ≤ price t K g L := by
  obtain ⟨ψ,hψ⟩ := ground_exists t K g L
  obtain ⟨v,hv⟩ := physical_exists t K g
  have hu := hv.twist_min
  have hh := abs_le.mp (cost (weave_local hψ.1) t K g L)
  rw [approx_weave hψ.1,hψ.average] at hh
  have hi := abs_le.mp (cost hu.1.1 t K g L)
  rw [mean_same hu.1,hu.value] at hi
  have he := hu.2 _ (mean_ti hψ.1)
  rw [hu.value] at he
  rw [abs_le]
  constructor <;> linarith only [he,hh,hi,box_comparison hu.1.1 t K g L]

theorem uniform (K g : ℝ) (L : ℕ) :
    |FiniteSweep.level L g K - energyDensity g K| ≤ (1+|K|)*(4+8*|g|)/((L:ℝ)+3) := by
  rw [FiniteSweep.level,energy_eq]
  simpa [price] using two_sided (1/2) K g L

end Surface
end FrustratedXXZ
