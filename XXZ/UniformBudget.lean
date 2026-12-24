module

public import XXZ.Retune
public import XXZ.Tangent

/-!
# Uniform budgets for translates with site-dependent weights
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator


open Expansion Upper

abbrev Mask := (L : ℕ) → Site L → ℝ

def wordSum (f : Mask) (w : Word Cell) : BulkOp :=
  fun L => ∑ x, ((f L x):ℂ) • atSite x w

def flat (w : Word Cell) : BulkOp := wordSum (fun _ _ => 1) w

theorem flat_eq (w : Word Cell) (L : ℕ) : flat w L = ∑ x : Site L, atSite x w := by
  simp [flat,wordSum]

theorem of_sites {X : Type} {w : Word X} {x : X} (h : x ∈ sites w) :
    ∃ z ∈ w, z.1 = x := List.mem_map.mp (List.mem_toFinset.mp h)

theorem word_budget (w : Word Cell) (hw : 0 < w.length) {f : Mask}
    {a : ℝ} (ha : 0 ≤ a) (hc : ∀ L x, |f L x| ≤ a) (L : ℕ) :
    Budget w.length ((sites w).card * a) (wordSum f w L) := by
  refine ⟨by positivity,Site L,inferInstance,fun x => relabel (shiftMap L x) w,
    fun x => (f L x : ℂ),fun i => by simp [relabel,hw],?_,rfl⟩
  intro x
  let m := (sites w).image (fun z => x - project L z)
  have hs (y : Site L) (h : y ∉ m) : x ∉ sites (relabel (shiftMap L y) w) := by
    intro hy
    obtain ⟨z,hz,he⟩ := of_sites hy
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hz
    exact h (mem_image.mpr ⟨u.1,mem_sites hu,sub_eq_iff_eq_add.mpr he.symm⟩)
  rw [← sum_subset (subset_univ m) (fun y _ hy => by simp [cost,hs y hy])]
  apply (sum_le_sum (g := fun _ => a) ?_).trans
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr card_image_le) ha
  intro y _
  unfold cost
  split
  · simpa using hc L y
  exact ha

theorem flat_local (w : Word Cell) (hw : 0 < w.length) : LocalSum (flat w) :=
  ⟨_,_,word_budget w hw zero_le_one (fun _ _ => by simp)⟩

theorem total_eq (c : Weights) :
    Expansion.total c = ∑ i, c i • flat (shape i) := by
  funext L
  simp only [Expansion.total,Finset.sum_apply,Pi.smul_apply,flat_eq,smul_sum]
  rw [sum_comm]

theorem total_local (c : Weights) : LocalSum (Expansion.total c) := by
  rw [total_eq]
  refine LocalSum.sum _ (fun i _ => (flat_local _ ?_).scale _)
  rcases i with _|(_|(_|⟨_,false|true⟩)) <;> simp [shape]

def base (t K μ : ℝ) : BulkOp := -hamiltonian t K μ

theorem base_eq (t K μ : ℝ) : base t K μ = -Expansion.total (Expansion.field t K μ 0) := by
  funext L
  simp [base,field_total,fieldOp]

theorem base_local (t K μ : ℝ) : LocalSum (base t K μ) := by
  rw [base_eq]
  exact (total_local _).neg

def spins : BulkOp := fun L => ∑ i : Site L, W i

theorem spins_eq :
    spins = Complex.I • (flat [(0,false)] - flat [(0,true)]) := by
  funext L
  simp [spins,W,flat_eq,atSite,shiftMap,← smul_sum,sum_sub_distrib]

theorem spins_local : LocalSum spins := by
  rw [spins_eq]
  exact ((flat_local _ (by simp)).sub (flat_local _ (by simp))).scale _

end XY.Square.Pulse
