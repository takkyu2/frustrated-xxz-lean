module

public import J1J2.SeamLayer

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

namespace Seam

open XY Matrix Finset SquareBand
open scoped MatrixOrder


variable {ω : State} {U : Op Bool}

/-- Pair of boundary seams influencing a two-column strip observation. -/
def stitches (U : Op Bool) (x j : ℤ) (s : Finset Cell) :=
  (if tag x j 0 ∈ s then extendOp (small 0) U else 1) *
  (if tag x j 1 ∈ s then extendOp (small 1) U else 1)

def coat (U : Op Bool) := extendOp (small 0) U * extendOp (small 1) U

theorem coat_unit (hu : IsGate U) : IsGate (coat U) :=
  (isGate_extend _ hu).mul (isGate_extend _ hu)

theorem different (x j : ℤ) : tag x j 0 ≠ tag x j 1 := by simp [tag]

theorem close_stitch (x j : ℤ) {s : Finset Cell} {p : Cell} (hp : p ∉ s)
    {i : Fin 2} (hi : p = tag x j i) :
    stitches U x j (insert p s) = extendOp (small i) U * stitches U x j s := by
  subst p
  have h : Commute (extendOp (small 1) U) (extendOp (small 0) U) := by
    apply disjoint_commute
    exact fun a b he => (by decide : (1:Fin 2) ≠ 0) (congrArg Prod.fst he)
  fin_cases i
  · change tag x j 0 ∉ s at hp
    simp [stitches,hp,(different x j).symm]
  · change tag x j 1 ∉ s at hp
    simp [stitches,hp,different x j]
    split
    · exact h.eq.symm
    simp

theorem closed_finite (hω : Valid ω) (hu : IsGate U) (s : Finset Cell) :
    ∃ v : State, Valid v ∧ ∀ x j, pull (patch x j) v =
      basisChange (pull (patch x j) ω) (stitches U x j s) := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨ω,hω,fun x j => ?_⟩
    simp [stitches,no_change _ (hω.rep _)]
  | @insert p s hp ih =>
    obtain ⟨v,hv,hh⟩ := ih
    refine ⟨post v (across p) U,post_valid hv hu _,?_⟩
    intro x j
    by_cases h : ∃ i, p = tag x j i
    · obtain ⟨i,hi⟩ := h
      rw [close_stitch x j hp hi,hi,across_eq,local_gate hv,hh,repeat_change]
    have h₀ : p ≠ tag x j 0 := fun e => h ⟨_,e⟩
    have h₁ : p ≠ tag x j 1 := fun e => h ⟨_,e⟩
    rw [far hv hu _ _ (elsewhere p x j h₀ h₁),hh]
    simp [stitches,h₀.symm,h₁.symm]

theorem closed_all (hω : Valid ω) (hu : IsGate U) :
    ∃ v : State, Valid v ∧ ∀ x j, pull (patch x j) v =
      basisChange (pull (patch x j) ω) (coat U) := by
  let s (n : ℕ) := Icc (-(n:ℤ)) n
  choose v hv hh using fun n => closed_finite hω hu (s n ×ˢ s n)
  obtain ⟨m,_,p,hp,hlim⟩ := (table_compact _).tendsto_subseq (x:=v) (fun n => (hv n).mem)
  refine ⟨m,valid_closed.mem_of_tendsto hlim (Eventually.of_forall fun _ => hv _),?_⟩
  intro x j
  have lim : Tendsto (fun n => pull (patch x j) (v (p n))) atTop (𝓝 (pull (patch x j) m)) :=
    (continuous_relabel (patch x j)).continuousAt.tendsto.comp hlim
  apply tendsto_nhds_unique lim
  apply tendsto_const_nhds.congr'
  filter_upwards [hp.tendsto_atTop.eventually (eventually_ge_atTop (x.natAbs+j.natAbs+2))]
    with n hn
  have ht (i : Fin 2) : tag x j i ∈ s (p n) ×ˢ s (p n) := by
    simp only [tag,s,mem_product,mem_Icc]
    omega
  rw [hh]
  simp only [stitches,ht,ite_true,coat]

def includePatch : Patch ↪ Plate where
  toFun p := ((p.1,⟨(p.2.val+1)%4,by omega⟩),decide (3 ≤ p.2.val))
  inj' := by decide

theorem slab_patch (x j : ℤ) :
    patch x j = includePatch.trans (slab x j) := by
  apply Function.Embedding.ext
  rintro ⟨i,a⟩
  refine Prod.ext rfl ?_
  change 4*j+1+a.val = 4*base j (decide (3 ≤ a.val)) + ↑((a.val+1)%4)
  simp only [base,decide_eq_true_eq]
  split <;> omega

def joined (m : Table Panel) (U : Op Bool) : Table Patch :=
  basisChange (pull includePatch (productState m m)) (coat U)

variable {d k : Type} [Fintype k] [Fintype d] [DecidableEq d]
variable {K : k → Config Row → Strip.Mat d} {ρ : Strip.Mat d}

theorem joined_state (h : Strip.Flow K ρ ρ) (hd : ρ.PosSemidef) (ht : ρ.trace = 1)
    (hu : IsGate U) :
    ∃ ω : State, Valid ω ∧ ∀ x j, pull (patch x j) ω = joined (finite K ρ 2) U := by
  obtain ⟨m,hm,he⟩ := plane_of_strips h hd ht
  obtain ⟨v,hv,hv'⟩ := closed_all hm hu
  refine ⟨v,hv,fun x j => ?_⟩
  rw [hv',slab_patch,← pull_comp,he,joined]

end Seam

end FrustratedXXZ
