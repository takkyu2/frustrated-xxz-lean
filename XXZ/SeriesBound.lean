module

public import XXZ.Curve
public import XXZ.Partition

/-!
# Summation of the centered product expansion
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Upper


open scoped Matrix.Norms.Operator
open Finset Function Sections

variable {X ι : Type} [Fintype X] [Fintype ι] [DecidableEq ι] {ψ : Wave X} {T : Op X}
  {τ : ι → ℕ} {p q : ℕ} {s : Finset ι} {U : (ι → Op X) → Op X}

structure Control (ψ : Wave X) (T : Op X) (τ : ι → ℕ) (D : ι → Op X)
    (b : ι → ι → ℝ) : Prop where
  pos : ∀ i j, 0 ≤ b i j
  diag : ∀ i, b i i = 0
  symm : ∀ i j, b i j = b j i
  bound : ∀ i j, i ≠ j → ‖cov ψ (T^Nat.dist (τ i) (τ j)) (D i) (D j)‖ ≤ b i j

namespace Schedule

variable {k : ℕ} {B η : ℝ} {A : ι → ℂ → Op X} {D : ι → Op X} {b : ι → ι → ℝ}
  (h : Schedule T τ p q univ U) (ht : Flow ψ T) (hc : ∀ i, Curve k B (A i) (D i))
  (hp : Law ψ) (hcorr : Control ψ T τ D b)

include h ht hc hp hcorr

theorem cross_bound {i : ι} (hi : i ∈ s) :
    ‖Pair.cross (Sections.slice (h.map ψ) s A i) 0‖ ≤ ∑ j ∈ s, b i j := by
  rw [Sections.cross _ hi (fun j _ => (hc j).slope) (fun j _ => (hc j).zero) (h.idle_ev ht hp.unit)]
  refine (norm_sum_le ..).trans ?_
  rw [← sum_erase_add _ (b i) hi,hcorr.diag,add_zero]
  apply sum_le_sum
  intro j hj
  have hn := (mem_erase.mp hj).1.symm
  change ‖ev ψ (U (update (update (fun _ => 1) i (D i)) j (D j))) -
    ev ψ (U (update (fun _ => 1) i (D i))) * ev ψ (U (update (fun _ => 1) j (D j)))‖ ≤ _
  rw [h.single_ev ht (mem_univ _),h.single_ev ht (mem_univ _),norm_sub_rev]
  rcases h.double_ev ht (mem_univ i) (mem_univ j) hn (D i) (D j) with he|he
  · rw [he]
    exact hcorr.bound i j hn
  · rw [he,mul_comm (ev ψ _),hcorr.symm]
    exact hcorr.bound j i hn.symm

theorem centered_bound (hr : Plain ψ) (hb : 0 ≤ B) (he : ∀ i, ev ψ (A i 1) = 0)
    (hη : 0 < η) (hu : η ≤ 1) (s : Finset ι) :
    ‖h.map ψ (track s A 1)‖ ≤
    (2*η)^s.card * Subsets.weight (fun i j => (factor k η / η)^2 * b i j) s * B^s.card := by
  let G := fun x => h.map ψ (track s A x)
  let F := fun i => Sections.slice (h.map ψ) s A i
  have ho : ev ψ (U (track s A 0)) = 1 := by
    rw [track_zero (fun j _ => (hc j).zero),h.idle_ev ht hp.unit]
  have hz (i) (hi : i ∈ s) : F i 1 0 = 0 := by
    change ev ψ (U (cut s A i 1 0)) = 0
    rw [cut,track_zero (fun j _ => (hc j).zero),h.single_ev ht (mem_univ i),he]
  have hd (i) (hi : i ∈ s) (z) : F i z z = G z := by
    simp only [F,G,Sections.slice,diagonal hi]
  have hl := h.diagonal_line ht hc s
  have hm := many s G F (hl.entries.ev ψ) (hp.nz hl (ho.trans_ne one_ne_zero))
    (fun _ hi => h.pairs ht hc hp hr hi) hz hd
    (sum_dx _ (fun j _ => (hc j).diff)) hη hu
  refine hm.trans (mul_le_mul ?_ (h.top_le ht hc s hb hp.unit) (norm_nonneg _) ?_)
  · exact Subsets.weight_bound hcorr.pos (factor_pos k hη).le hη s (fun _ _ => norm_nonneg _)
      (fun _ hi => h.cross_bound ht hc hp hcorr hi)
  · unfold Subsets.weight
    positivity

omit ht hc hp hcorr in
theorem expansion (A : ι → Op X) (z : ι → ℂ) :
    ev ψ (U (fun i => 1 + z i • A i)) =
    ∑ s : Finset ι, (∏ i ∈ s, z i) * ev ψ (U (fun i => if i ∈ s then A i else 1)) := by
  let M := (h.map ψ).toMultilinearMap
  let e := fun _ : ι => (1 : Op X)
  have he : (fun i => 1 + z i • A i) = (fun i => z i • A i) + e := by
    funext i
    exact add_comm _ _
  rw [he]
  refine (M.map_add_univ _ _).trans (sum_congr rfl ?_)
  intro s _
  let m := s.piecewise A e
  have hh : s.piecewise (fun i => z i • A i) e = s.piecewise (fun i => z i • m i) m := by
    funext i
    by_cases hi : i ∈ s <;> simp [m,hi]
  rw [hh,M.map_piecewise_smul]
  rfl

theorem sum_bound (hr : Plain ψ) (hb : 0 ≤ B) (he : ∀ i, ev ψ (A i 1) = 0)
    (hη : 0 < η) (hu : η ≤ 1) {z : ι → ℂ} {r R : ℝ} (hz : ∀ i, ‖z i‖ ≤ r) (hr' : 0 ≤ r)
    (hR : ∀ j, ∑ i, b i j ≤ R) (hR' : 0 ≤ R)
    (hs : (factor k η / η)^2 * R * (2*η*B*r) ≤ 1/2) :
    ‖ev ψ (U (fun i => 1 + z i • A i 1))‖ ≤ Real.exp (2 * Fintype.card ι * (2*η*B*r)) := by
  let d := fun i j => (factor k η / η)^2 * b i j
  have hd (i j) : 0 ≤ d i j := mul_nonneg (sq_nonneg _) (hcorr.pos i j)
  rw [h.expansion]
  refine (norm_sum_le ..).trans (le_trans (b := Subsets.Z d (2*η*B*r)) ?_ ?_)
  · apply sum_le_sum
    intro s _
    rw [norm_mul,norm_prod]
    have hv : ∏ i ∈ s, ‖z i‖ ≤ r^s.card := by
      rw [← prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hz i)
    refine (mul_le_mul hv (h.centered_bound ht hc hp hcorr hr hb he hη hu s)
      (norm_nonneg _) (by positivity)).trans ?_
    dsimp only [d]
    apply le_of_eq
    simp only [mul_pow]
    ring
  · refine Subsets.exponential hd (fun i => by simp [d,hcorr.diag]) ?_
      (mul_nonneg (sq_nonneg _) hR') (by positivity) hs
    intro j
    unfold d
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (hR j) (sq_nonneg _)

end Schedule

end XY.Square.Upper
