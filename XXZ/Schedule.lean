module

public import XXZ.Gamma

/-!
# Ordered products of insertions interleaved with time propagation
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Upper


open Finset Function
open scoped Matrix.Norms.Operator

variable {ι X : Type} [dι : DecidableEq ι] [Fintype X]

/-- A product between integer times. The timestamp of each slot is fixed in advance. -/
inductive Schedule (T : Op X) (τ : ι → ℕ) :
    ℕ → ℕ → Finset ι → ((ι → Op X) → Op X) → Prop
  | wait (p n : ℕ) : Schedule T τ p (p+n) ∅ (fun _ => T^n)
  | slot (i : ι) : Schedule T τ (τ i) (τ i) {i} (fun A => A i)
  | join {l m r : ℕ} {s u : Finset ι} {U V}
      (hu : Schedule T τ l m s U) (hv : Schedule T τ m r u V) (hd : Disjoint s u) :
      Schedule T τ l r (s ∪ u) (fun A => U A * V A)

namespace Schedule

variable {T : Op X} {τ : ι → ℕ} {p q : ℕ} {s : Finset ι} {U : (ι → Op X) → Op X}
variable (h : Schedule T τ p q s U)
include h

theorem cont : Continuous U := by
  induction h with
  | wait => exact continuous_const
  | slot i => exact continuous_apply i
  | join _ _ _ ih ik => exact ih.mul ik

theorem timed : p ≤ q ∧ ∀ i ∈ s, p ≤ τ i ∧ τ i ≤ q := by
  induction h with
  | wait => simp
  | slot => simp
  | join _ _ _ ih ik =>
    refine ⟨ih.1.trans ik.1,fun i hi => ?_⟩
    rcases mem_union.mp hi with hi|hi
    · exact ⟨(ih.2 i hi).1,(ih.2 i hi).2.trans ik.1⟩
    · exact ⟨ih.1.trans (ik.2 i hi).1,(ik.2 i hi).2⟩

theorem congr {A B : ι → Op X} (he : ∀ i ∈ s, A i = B i) : U A = U B := by
  induction h with
  | wait => rfl
  | slot => exact he _ (mem_singleton_self _)
  | join _ _ _ ih ik =>
    dsimp only
    rw [ih (fun i hi => he i (mem_union_left _ hi)),ik (fun i hi => he i (mem_union_right _ hi))]

theorem skip {i : ι} (hi : i ∉ s) (A : ι → Op X) (a : Op X) : U (update A i a) = U A :=
  h.congr fun _ hj => update_of_ne (ne_of_mem_of_not_mem hj hi) _ _

theorem update_linear (A : ι → Op X) (i : ι) (hi : i ∈ s) (a b : Op X) (z : ℂ) :
    U (update A i (a+b)) = U (update A i a) + U (update A i b) ∧
    U (update A i (z • a)) = z • U (update A i a) := by
  induction h with
  | wait => simp at hi
  | slot => obtain rfl := mem_singleton.mp hi; simp
  | join hu hv hd ih ik =>
    rcases mem_union.mp hi with hi|hi
    · have hn := disjoint_left.mp hd hi
      simp only [hv.skip hn,(ih hi).1,(ih hi).2,add_mul,Matrix.smul_mul]
      trivial
    · have hn := disjoint_right.mp hd hi
      simp only [hu.skip hn,(ik hi).1,(ik hi).2,mul_add,Matrix.mul_smul]
      trivial

variable {ψ : Wave X}

theorem entries {A : ι → ℂ → Op X} (d : ι → ℕ)
    (ha : ∀ i ∈ s, Entries (d i) (A i)) :
    Entries (∑ i ∈ s, d i) (fun z => U (fun i => A i z)) := by
  induction h with
  | wait _ _ => rw [sum_empty]; exact Entries.const 0 _
  | slot i => rw [sum_singleton]; exact ha _ (mem_singleton_self _)
  | join _ _ hd ih ik =>
    rw [sum_union hd]
    exact (ih (fun i hi => ha i (mem_union_left _ hi))).mul
      (ik (fun i hi => ha i (mem_union_right _ hi)))

theorem lines (ht : Flow ψ T) {A : ι → ℂ → Op X} (d : ι → ℕ)
    (ha : ∀ i ∈ s, Line (d i) (A i)) :
    Line (∑ i ∈ s, d i) (fun z => U (fun i => A i z)) := by
  induction h with
  | wait p n => rw [sum_empty]; exact Line.const (ht.pow n).good
  | slot i => rw [sum_singleton]; exact ha _ (mem_singleton_self _)
  | join _ _ hd ih ik =>
    rw [sum_union hd]
    exact (ih (fun i hi => ha i (mem_union_left _ hi))).mul
      (ik (fun i hi => ha i (mem_union_right _ hi)))

theorem fixed (ht : Flow ψ T) {A : ι → Op X} (ha : ∀ i ∈ s, Fixed (A i)) : Fixed (U A) := by
  induction h with
  | wait p n => exact (ht.pow n).real
  | slot i => exact ha _ (mem_singleton_self _)
  | join _ _ _ ih ik =>
    exact (ih (fun i hi => ha i (mem_union_left _ hi))).mul
      (ik (fun i hi => ha i (mem_union_right _ hi)))

theorem small (ht : Flow ψ T) {A : ι → Op X} (d : ι → ℝ)
    (ha : ∀ i ∈ s, Small (A i) (d i)) : Small (U A) (∏ i ∈ s, d i) := by
  induction h with
  | wait p n => rw [prod_empty]; exact (ht.pow n).small
  | slot i => rw [prod_singleton]; exact ha _ (mem_singleton_self _)
  | join _ _ hd ih ik =>
    rw [prod_union hd]
    exact (ih (fun i hi => ha i (mem_union_left _ hi))).mul
      (ik (fun i hi => ha i (mem_union_right _ hi)))

theorem idle : U (fun _ => 1) = T^(q-p) := by
  induction h with
  | wait p n => simp
  | slot => simp
  | join hu hv _ ih ik =>
    have hp := hu.timed.1
    have hq := hv.timed.1
    dsimp only
    rw [ih,ik,← pow_add]
    congr 1
    omega

omit h

variable [Fintype ι]

def map (h : Schedule T τ p q univ U) (ψ : Wave X) :
    ContinuousMultilinearMap ℂ (fun _ : ι => Op X) ℂ where
  toFun A := ev ψ (U A)
  map_update_add' := by
    intro inst A i a b
    cases Subsingleton.elim inst dι
    rw [(h.update_linear A i (mem_univ _) a b 1).1,ev_add]
  map_update_smul' := by
    intro inst A i c a
    cases Subsingleton.elim inst dι
    rw [(h.update_linear A i (mem_univ _) a 0 c).2,ev_smul]
    rfl
  cont := by
    have hc : Continuous (fun B : Op X => ev ψ B) := by
      unfold ev Matrix.mulVec dotProduct
      fun_prop
    exact hc.comp h.cont

end Schedule

end XY.Square.Upper
