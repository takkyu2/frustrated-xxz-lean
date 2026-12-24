module

public import XXZ.Operation

/-!
# Independent applications to disjoint subsystems
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Instrument


open Matrix
variable {X Y Z ι : Type} [Fintype X] [Fintype Y] [Fintype Z]
  {r c : ℝ} {B C D F H : Op X}

theorem adjust_add (H F : Op X) (r c : ℝ)
    (hb : Commute D B) (hb' : Commute D Bᴴ) (hc : Commute D C) :
    adjust (H+D) B C F r c = adjust H B C F r c := by
  have hg := hb'.mul_right hb
  have h1 : (H + D + F) * B - B*(H+D) = (H+F)*B-B*H := by
    rw [add_right_comm,add_mul,mul_add,hb.eq]; abel
  have h2 : Bᴴ*(H+D+F)-(H+D)*Bᴴ = Bᴴ*(H+F)-H*Bᴴ := by
    rw [add_right_comm,mul_add,add_mul, hb'.eq]; abel
  have h3 (A : Op X) (ha : Commute D A) :
      (H+D)*A-A*(H+D) = H*A-A*H := by
    rw [add_mul,mul_add,ha.eq]; abel
  simp only [adjust,dissipate,remainder,h1,h2,h3 _ hg,h3 _ hc]

def Enabled (H : Op Y) (f : X ↪ Y) (F Q : Op X) : Prop :=
  ∀ T : Op Y, (∀ A, Commute T (extendOp f A)) →
    Lower (H+T) → Lower (H+T+extendOp f F) → Lower (H+T+extendOp f Q)

theorem enable (J : Op Y) (f : X ↪ Y) (u : Z ↪ X) (B C : Op Z)
    (F H : Op X) (hk : 0 ≤ c) (hr : 0 < r)
    (hc : Cᴴ*C = (c:ℂ) • (1 : Op Z) - (Bᴴ*B)*(Bᴴ*B))
    (hj : ∀ A : Op Z, Commute (J - extendOp f H) (extendOp f (extendOp u A))) :
    Enabled J f F (adjust H (extendOp u B) (extendOp u C) F r c) := by
  intro T ht ha hb
  have hcc := congrArg (fun A => extendOp f (extendOp u A)) hc
  simp only [extend_mul,extend_sub,extend_smul,extend_one,extend_adj] at hcc
  have he := apply_one ha hb hk hr hcc
  have ht' (A : Op Z) := (hj A).add_left (ht (extendOp u A))
  have hh := ht' Bᴴ
  rw [extend_adj,extend_adj] at hh
  have hx := adjust_add (extendOp f H) (extendOp f F) r c (ht' B) hh (ht' C)
  rw [show extendOp f H + (J - extendOp f H + T) = J+T by abel] at hx
  rw [hx] at he
  simpa only [adjust,dissipate,remainder,extend_smul,extend_add,extend_sub,extend_mul,
    extend_adj] using he

variable {J : Op Y} {s : Finset ι} {f : ι → X ↪ Y} {Q : Op X}

theorem many_core (he : ∀ i ∈ s, Enabled J (f i) F Q)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x y, f i x ≠ f j y)
    (T : Op Y) (ht : ∀ i ∈ s, ∀ A, Commute T (extendOp (f i) A))
    (hp : ∀ u ⊆ s, Lower (J+T+∑ i ∈ u, extendOp (f i) F)) :
    Lower (J+T+∑ i ∈ s, extendOp (f i) Q) := by
  induction s using Finset.induction_on generalizing T with
  | empty => simpa only [Finset.sum_empty] using hp ∅ (Finset.Subset.refl _)
  | @insert i s hi ih =>
    have hi' := Finset.mem_insert_self i s
    have hs (j) (hj : j ∈ s) : j ∈ insert i s := Finset.mem_insert_of_mem hj
    have ih' := ih (fun j hj => he j (hs j hj))
      (fun j hj k hk => hd j (hs j hj) k (hs k hk))
    have hq (j) (hj : j ∈ s) (A B : Op X) :
        Commute (extendOp (f i) A) (extendOp (f j) B) :=
      disjoint_commute _ _ _ _ (hd i hi' j (hs j hj) (fun h => hi (h.symm ▸ hj)))
    let S := ∑ j ∈ s, extendOp (f j) Q
    have ha : Lower (J+T+S) := ih' T (fun j hj => ht j (hs j hj))
      (fun u hu => hp u (hu.trans (Finset.subset_insert _ _)))
    have hb : Lower (J+(T+extendOp (f i) F)+S) := by
      apply ih' (T+extendOp (f i) F) (fun j hj A => (ht j (hs j hj) A).add_left (hq j hj _ _))
      intro u hu
      have hv := hp (insert i u) (Finset.insert_subset_insert i hu)
      rw [Finset.sum_insert (show i ∉ u from fun a => hi (hu a))] at hv
      convert hv using 1
      abel
    have hh := he i hi' (T+S) (fun A => (ht i hi' A).add_left
      (Commute.sum_left _ _ _ (fun j hj => (hq j hj A Q).symm)))
    rw [Finset.sum_insert hi]
    change Lower (J+T+(extendOp (f i) Q+S))
    rw [add_comm _ S,← add_assoc,add_assoc J T]
    apply hh
    · rwa [← add_assoc]
    · convert hb using 1
      abel

theorem many (he : ∀ i ∈ s, Enabled J (f i) F Q)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ x y, f i x ≠ f j y)
    (hp : ∀ u ⊆ s, Lower (J+∑ i ∈ u, extendOp (f i) F)) :
    Lower (J+∑ i ∈ s, extendOp (f i) Q) := by
  simpa only [add_zero] using many_core he hd 0 (fun _ _ _ => Commute.zero_left _)
    (by simpa only [add_zero] using hp)

end XY.Square.Instrument
