module

public import XXZ.Disk
public import XY.Model

/-!
# The multi-affine symbol of a full spin matrix
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Disk

open Finset

def leg (z : ℂ) (b : Bool) : ℂ := if b then z else 1

variable {X : Type} [Fintype X]
def mono (z : X → ℂ) (σ : Config X) : ℂ := ∏ i, leg (z i) (σ i)
def symbol (A : Op X) (x y : X → ℂ) :=
  ∑ σ, ∑ τ, A σ τ * (mono x σ * mono y τ)

def symbol2 (A : Op X) (z : X × Bool → ℂ) :=
  symbol A (fun i => z (i,false)) (fun i => z (i,true))

def NZ (A : Op X) := ∀ x y, Inside x → Inside y → symbol A x y ≠ 0
def Vanishes (A : Op X) := ∀ x y, Inside x → Inside y → symbol A x y = 0
def Stable (A : Op X) := NZ A ∨ Vanishes A

theorem stable_iff (A : Op X) : Stable A ↔ Regular (symbol2 A) := by
  have hb (x y : X → ℂ) (hx : Inside x) (hy : Inside y) :
      Inside (fun p : X × Bool => if p.2 then y p.1 else x p.1) := by
    rintro ⟨i,b⟩; cases b
    · exact hx i
    exact hy i
  have hs (x y : X → ℂ) : symbol2 A (fun p => if p.2 then y p.1 else x p.1) = symbol A x y := by
    simp only [symbol2,Bool.false_eq_true,ite_false,ite_true]
  constructor
  · rintro (h|h)
    · exact Or.inl fun z hz => h _ _ (fun i => hz (i,false)) (fun i => hz (i,true))
    · exact Or.inr fun z hz => h _ _ (fun i => hz (i,false)) (fun i => hz (i,true))
  · rintro (h|h)
    · exact Or.inl fun x y hx hy => by rw [← hs x y]; exact h _ (hb x y hx hy)
    · exact Or.inr fun x y hx hy => by rw [← hs x y]; exact h _ (hb x y hx hy)

variable [DecidableEq X]

omit [Fintype X] in
theorem multi_sum {Y : Type} [Fintype Y] (f : Y → (X → ℂ) → ℂ) (h : ∀ a, Multi (f a)) :
    Multi (fun z => ∑ a, f a z) := by
  intro x i
  choose a b he using fun s => h s x i
  refine ⟨∑ s, a s,∑ s, b s,fun z => ?_⟩
  simp only [he,sum_add_distrib,sum_mul]

theorem multi_entry (a : ℂ) (σ τ : Config X) :
    Multi (fun z : X × Bool → ℂ => a * (mono (fun i => z (i,false)) σ *
      mono (fun i => z (i,true)) τ)) := by
  rintro z ⟨i,b⟩
  let u (j : X) := leg (z (j,false)) (σ j)
  let v (j : X) := leg (z (j,true)) (τ j)
  let k := a * ((∏ j ∈ univ.erase i, u j) * ∏ j ∈ univ.erase i, v j)
  have he (s : ℂ) :
      a * (mono (fun j => Function.update z (i,b) s (j,false)) σ *
      mono (fun j => Function.update z (i,b) s (j,true)) τ) =
      k * (leg (if b then z (i,false) else s) (σ i) *
        leg (if b then s else z (i,true)) (τ i)) := by
    let f (j : X) := leg (Function.update z (i,b) s (j,false)) (σ j)
    let g (j : X) := leg (Function.update z (i,b) s (j,true)) (τ j)
    have hx : (∏ j ∈ univ.erase i, f j) = ∏ j ∈ univ.erase i, u j := by
      refine prod_congr rfl fun j hj => ?_
      simp [f,u,(mem_erase.mp hj).1]
    have hy : (∏ j ∈ univ.erase i, g j) = ∏ j ∈ univ.erase i, v j := by
      refine prod_congr rfl fun j hj => ?_
      simp [g,v,(mem_erase.mp hj).1]
    change a * ((∏ j, f j) * ∏ j, g j) = _
    rw [← mul_prod_erase _ f (mem_univ i),← mul_prod_erase _ g (mem_univ i),hx,hy]
    cases b <;> simp only [k,f,g,Function.update_apply,Prod.mk.injEq] <;> simp <;> ring
  let c (s : ℂ) := k * (leg (if b then z (i,false) else s) (σ i) *
    leg (if b then s else z (i,true)) (τ i))
  refine ⟨c 0,c 1 - c 0,fun s => ?_⟩
  dsimp only
  rw [he]
  cases b <;> cases hσ : σ i <;> cases hτ : τ i <;> simp [c,leg,hσ,hτ] <;> ring

theorem multi_symbol (A : Op X) : Multi (symbol2 A) := by
  unfold symbol2 symbol
  apply multi_sum
  intro σ
  apply multi_sum
  exact fun τ => multi_entry _ _ _

omit [DecidableEq X] in
theorem continuous_symbol (x y : X → ℂ) : Continuous (fun A : Op X => symbol A x y) := by
  unfold symbol
  fun_prop

theorem stable_limit {ι : Type} {l : Filter ι} [NeBot l] {A : ι → Op X} {B : Op X}
    (h : ∀ᶠ n in l, Stable (A n)) (ht : Tendsto A l (𝓝 B)) : Stable B := by
  simp only [stable_iff] at h ⊢
  exact regular_limit (fun n => multi_symbol (A n)) h
    (fun x => ((continuous_symbol _ _).tendsto _).comp ht) (multi_symbol _)

end XY.Square.Disk
