module

public import XXZ.WallAlgebra

/-!
# Wall generating matrices, their commutator with the size and localization
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Walls

open Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator symmDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def near (D : ι → Index ι) (e : ι) := univ.filter fun F : Index ι => ¬Disjoint F (reach D e)

def locals (v : Coeff ι) (s : Finset (Index ι)) : Mat ι :=
  ∑ F ∈ s, (v F / (F.card : ℂ)) • create F

def field (v : Coeff ι) := locals v univ

def hits (D : ι → Index ι) (F : Index ι) := univ.filter fun e => ¬Disjoint F (reach D e)

omit [Fintype ι] in
theorem locals_sub (u v : Coeff ι) (s : Finset (Index ι)) :
    locals (u-v) s = locals u s - locals v s := by
  simp only [locals,Pi.sub_apply,sub_div,sub_smul,sum_sub_distrib]

theorem locals_comm (u v : Coeff ι) (s t : Finset (Index ι)) :
    Commute (locals u s) (locals v t) := by
  apply Commute.sum_left
  intro F _
  apply Commute.sum_right
  intro G _
  exact ((cr_comm F G).smul_left _).smul_right _

theorem comm_create (v : Coeff ι) (F : Index ι) :
    Commute (create F) (field v) := by
  apply Commute.sum_right
  intro G _
  exact (cr_comm F G).smul_right _

theorem comm_size (v : Coeff ι) :
    field v * size ι - size ι * field v =
      ∑ F, (if F = ∅ then (0 : ℂ) else v F) • create F := by
  simp only [field,locals,Finset.sum_mul,Finset.mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro F _
  rw [smul_mul_assoc,mul_smul_comm,← smul_sub,cr_size,smul_smul]
  by_cases h : F = ∅
  · simp [h]
  · rw [ite_eq_right h,div_mul_cancel₀ _ (by exact_mod_cast (card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr h)))]

theorem comm_twice (v : Coeff ι) :
    Commute (field v * size ι - size ι * field v) (field v) := by
  rw [comm_size]
  apply Commute.sum_left
  exact fun F _ => (comm_create v F).smul_left _

theorem localize (v : Coeff ι) (D : ι → Index ι) (e : ι) :
    Commute (locals v (near D e)ᶜ) (flip D e) := by
  apply Commute.sum_left
  intro F h
  exact (cr_fl D e (F := F) (by simpa [near] using h)).smul_left _

theorem degree {D : ι → Index ι}
    (h : ∀ f, (univ.filter fun e => f ∈ reach D e).card ≤ 8) (F : Index ι) :
    (hits D F).card ≤ 8 * F.card := by
  let k (f : ι) := univ.filter fun e => f ∈ reach D e
  have hs : hits D F ⊆ F.biUnion k := by
    intro e he
    obtain ⟨f,hf,hg⟩ := not_disjoint_iff.mp (mem_filter.mp he).2
    exact mem_biUnion.mpr ⟨f,hf,mem_filter.mpr ⟨mem_univ _,hg⟩⟩
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  simpa [mul_comm] using sum_le_sum (s := F) (fun f _ => h f)

end XY.Square.Walls
