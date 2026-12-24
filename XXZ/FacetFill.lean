module

public import XXZ.FacetClock

/-!
# Spreading an extremal label along an even cycle
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Facet

open Finset Matrix NormedSpace Mirror
open scoped Matrix.Norms.Operator Fin.CommRing

variable {t K h β a c C ρ : ℝ} {L R : ℕ}

variable {X I : Type} [Fintype X] [Fintype I] {d : Cut X I} {A B F G : Op X} {P Q : Op I}

variable {m : ℕ} [NeZero m] {D : Type}

theorem back_step (hm : Even m) (u : Fin m) (b : Fin m → D) :
    (fold hm u).clone false b (u-1) = b u := by
  have hn : ¬front u (u-1) := by
    have h : (u-1)-u = -(1:Fin m) - 0 := by abel
    rw [front,h,back_val,Fin.val_zero]
    obtain ⟨k,hk⟩ := hm
    have := NeZero.pos m
    omega
  rw [Face.clone_flip _ b hn]
  change b (turn u (u-1)) = _
  rw [show turn u (u-1) = u by unfold turn; abel]

theorem front_step (hm : Even m) (u : Fin m) (b : Fin m → D) {i : ℕ} (hi : 2*i < m) :
    (fold hm u).clone false b (u+(i:Fin m)) = b (u+(i:Fin m)) := by
  apply Face.clone_left
  change front u (u+(i:Fin m))
  rw [front,add_sub_cancel_left,Fin.val_natCast,Nat.mod_eq_of_lt (by omega)]
  exact hi

theorem fill (hm : Even m) (P : (Fin m → D) → Prop)
    (hc : ∀ u b, P b → P ((fold hm u).clone false b))
    (b : Fin m → D) (hb : P b) (u : Fin m) : P (fun _ => b u) := by
  have hn := NeZero.pos m
  obtain ⟨k,hk⟩ := hm
  have h (l : ℕ) (hl : l ≤ k) :
      ∃ (a : Fin m → D) (v : Fin m), P a ∧ a v = b u ∧ ∀ i : ℕ, i < l → a (v+(i:Fin m)) = b u := by
    induction l with
    | zero => exact ⟨b,u,hb,rfl,fun i hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ l ih =>
      obtain ⟨a,v,ha,he,hi⟩ := ih (by omega)
      have hh : Even m := ⟨k,hk⟩
      refine ⟨_,v-1,hc v a ha,(back_step hh v a).trans he,?_⟩
      rintro (_|i) h'
      · simpa only [Nat.cast_zero,add_zero] using (back_step hh v a).trans he
      rw [Nat.cast_succ,show v-1+((i:Fin m)+1)=v+(i:Fin m) by abel,front_step hh _ _ (by omega)]
      exact hi i (by omega)
  obtain ⟨a,v,ha,_,hi⟩ := h k le_rfl
  have hh : Even m := ⟨k,hk⟩
  have all (i : Fin m) (hl : front v i) : a i = b u := by
    unfold front at hl
    simpa using hi (i-v).val (by omega)
  have he : (fold hh v).clone false a = fun _ => b u := by
    funext i
    by_cases h' : front v i
    · rw [Face.clone_left _ a h']
      exact all _ h'
    rw [Face.clone_flip _ a h']
    exact all _ ((front_turn hh v i).mpr h')
  exact he ▸ hc v a ha

end XY.Square.Facet
