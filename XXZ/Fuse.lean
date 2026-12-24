module

public import XXZ.Symbol

/-!
# Simultaneous disk contraction of finitely many pairs of variables
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Disk

open Finset
variable {X : Type} [Fintype X] [DecidableEq X]

def closedLeg (r : ℂ) (a b : Bool) := if a = b then leg r a else 0

def test (s : Finset X) (r x y : X → ℂ) (σ τ : Config X) (i : X) :=
  if i ∈ s then closedLeg (r i) (σ i) (τ i) else leg (x i) (σ i) * leg (y i) (τ i)

def packet (A : Op X) (s : Finset X) (r x y : X → ℂ) :=
  ∑ σ, ∑ τ, A σ τ * ∏ i, test s r x y σ τ i

def fuse (A : Op X) (r : X → ℂ) := ∑ σ, A σ σ * mono r σ

theorem packet_empty (A : Op X) (r x y : X → ℂ) : packet A ∅ r x y = symbol A x y := by
  simp [packet,symbol,mono,test,prod_mul_distrib]

theorem packet_full (A : Op X) (r x y : X → ℂ) : packet A univ r x y = fuse A r := by
  unfold packet fuse
  apply sum_congr rfl
  intro σ _
  rw [sum_eq_single σ]
  · simp [test,closedLeg,mono]
  · intro τ _ hne
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne.symm
    rw [prod_eq_zero (mem_univ i) (by simp [test,closedLeg,hi]),mul_zero]
  · simp

def weigh (A : Op X) (i : X) (s : Finset X) (r x y : X → ℂ) (B : Bool → Bool → ℂ) :=
  ∑ σ, ∑ τ, (A σ τ * ∏ j ∈ univ.erase i, test s r x y σ τ j) * B (σ i) (τ i)

theorem packet_next (A : Op X) {i : X} {s : Finset X} (hi : i ∉ s) (r x y : X → ℂ) (u v : ℂ) :
    packet A s r (Function.update x i u) (Function.update y i v) =
      weigh A i s r x y (fun a b => leg u a * leg v b) := by
  unfold packet weigh
  refine sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => ?_
  rw [← mul_prod_erase _ _ (mem_univ i)]
  have he : (∏ j ∈ univ.erase i, test s r (Function.update x i u) (Function.update y i v) σ τ j)
      = ∏ j ∈ univ.erase i, test s r x y σ τ j := by
    exact prod_congr rfl fun j hj => by simp [test,(mem_erase.mp hj).1]
  rw [he]
  simp only [test,hi,ite_false,Function.update_self]
  ring

theorem packet_closed (A : Op X) (i : X) (s : Finset X) (r x y : X → ℂ) :
    packet A (insert i s) r x y = weigh A i s r x y (closedLeg (r i)) := by
  unfold packet weigh
  refine sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => ?_
  rw [← mul_prod_erase _ _ (mem_univ i)]
  have he : (∏ j ∈ univ.erase i, test (insert i s) r x y σ τ j)
      = ∏ j ∈ univ.erase i, test s r x y σ τ j := by
    exact prod_congr rfl fun j hj => by simp [test,(mem_erase.mp hj).1]
  rw [he]
  simp only [test,mem_insert_self,ite_true]
  ring

def indicator (a b c d : Bool) : ℂ := if a=c ∧ b=d then 1 else 0

omit [Fintype X] [DecidableEq X] in
theorem join_zero_or_not {a b c d r : ℂ} {p : Prop} (hr : ‖r‖ < 1)
    (h : ∀ z w : ℂ, ‖z‖ < 1 → ‖w‖ < 1 →
      (a + b*z + c*w + d*(z*w) = 0 ↔ p)) :
    (a+d*r = 0 ↔ p) := by
  by_cases hp : p
  · refine iff_of_true ?_ hp
    have ha := (h 0 0 (by norm_num) (by norm_num)).mpr hp
    have hb := (h (1/2) (1/2) (by norm_num) (by norm_num)).mpr hp
    have hc := (h (-(1/2)) (-(1/2)) (by norm_num) (by norm_num)).mpr hp
    linear_combination (1-4*r)*ha + 2*r*hb + 2*r*hc
  · exact iff_of_false (join hr fun z w hz hw => mt (h z w hz hw).mp hp) hp

theorem weigh_join (A : Op X) (i : X) (s : Finset X) (r x y : X → ℂ) {p : Prop}
    (hr : ‖r i‖ < 1) (h : ∀ u v : ℂ, ‖u‖ < 1 → ‖v‖ < 1 →
      (weigh A i s r x y (fun a b => leg u a * leg v b) = 0 ↔ p)) :
    (weigh A i s r x y (closedLeg (r i)) = 0 ↔ p) := by
  let f := weigh A i s r x y
  let a := f (indicator false false)
  let b := f (indicator true false)
  let c := f (indicator false true)
  let d := f (indicator true true)
  have ho (u v : ℂ) : f (fun l m => leg u l * leg v m) = a+b*u+c*v+d*(u*v) := by
    simp only [a,b,c,d,f,weigh,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => ?_
    cases σ i <;> cases τ i <;> simp [leg,indicator]
  have hc : f (closedLeg (r i)) = a+d*(r i) := by
    simp only [a,d,f,weigh,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => ?_
    cases σ i <;> cases τ i <;> simp [closedLeg,leg,indicator]
  change f (closedLeg (r i)) = 0 ↔ p
  rw [hc]
  refine join_zero_or_not hr (b := b) (c := c) fun z w hz hw => ?_
  rw [← ho]
  exact h _ _ hz hw

theorem fuse_iff (A : Op X) (r : X → ℂ) {p : Prop}
    (hr : Inside r) (h : ∀ x y, Inside x → Inside y → (symbol A x y = 0 ↔ p)) :
    fuse A r = 0 ↔ p := by
  have hh (s : Finset X) : ∀ x y, Inside x → Inside y → (packet A s r x y = 0 ↔ p) := by
    induction s using Finset.induction_on with
    | empty => simpa only [packet_empty]
    | @insert i s hi ih =>
      intro x y hx hy
      rw [packet_closed]
      apply weigh_join _ _ _ _ _ _ (hr i)
      intro u v hu hv
      rw [← packet_next A hi]
      exact ih _ _ (hx.upd _ hu) (hy.upd _ hv)
  rw [← packet_full A r r r]
  exact hh _ r r hr hr

theorem NZ.fuse_ne {A : Op X} (h : NZ A) {r : X → ℂ} (hr : Inside r) : fuse A r ≠ 0 :=
  (fuse_iff A r (p := False) hr fun x y hx hy => iff_false_intro (h x y hx hy)).not.mpr not_false

end XY.Square.Disk
