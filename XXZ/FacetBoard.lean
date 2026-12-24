module

public import XXZ.FacetBand

/-!
# Three-dimensional chessboard bound with independent even cycle lengths
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Facet

open Finset Matrix NormedSpace Mirror
open scoped Matrix.Norms.Operator

variable {t K h β a c C ρ : ℝ} {L R : ℕ}

variable {X I : Type} [Fintype X] [Fintype I] {d : Cut X I} {A B F G : Op X} {P Q : Op I}

abbrev Grid (m n r : ℕ) := Fin m × Fin n × Fin r

variable {m n r : ℕ} {D : Type}

def byT : Grid m n r ≃ Fin m × Fin n × Fin r := Equiv.refl _

def byX : Grid m n r ≃ Fin n × Fin m × Fin r :=
  ⟨fun i => (i.2.1,i.1,i.2.2),fun i => (i.2.1,i.1,i.2.2),fun _ => rfl,fun _ => rfl⟩

def byY : Grid m n r ≃ Fin r × Fin m × Fin n :=
  ⟨fun i => (i.2.2,i.1,i.2.1),fun i => (i.2.1,i.2.2,i.1),fun _ => rfl,fun _ => rfl⟩

variable [NeZero m] [NeZero n] [NeZero r]

structure Tiles (hm : Even m) (hn : Even n) (hr : Even r) (f : (Grid m n r → D) → ℝ) : Prop where
  time : ∀ u, Balanced (band byT (fold hm u)) f
  hor : ∀ u, Balanced (band byX (fold hn u)) f
  vert : ∀ u, Balanced (band byY (fold hr u)) f

theorem Tiles.bound [Fintype D] {hm : Even m} {hn : Even n} {hr : Even r}
    {f : (Grid m n r → D) → ℝ} (h : Tiles hm hn hr f)
    (c : ℝ) (hc : ∀ d, f (fun _ => d) ≤ c) (a : Grid m n r → D) : f a ≤ c := by
  obtain ⟨b,_,hb⟩ := exists_max_image univ f ⟨a,mem_univ a⟩
  have h₁ : ∀ x, f x ≤ f (fun i => b (0,i.2)) :=
    sweep byT hm h.time b (fun x => hb x (mem_univ _)) 0
  have h₂ : ∀ x, f x ≤ f (fun i => b (0,0,i.2.2)) :=
    sweep byX hn h.hor _ h₁ 0
  have h₃ : ∀ x, f x ≤ f (fun _ => b (0,0,0)) :=
    sweep byY hr h.vert _ h₂ 0
  exact (h₃ a).trans (hc _)

variable {Z : Type} [Fintype Z] {hm : Even m} {hn : Even n} {hr : Even r}

def wager (s : ℝ) (E : Grid m n r → Z → Prop) (i : Grid m n r) (b : Bool) (z : Z) :=
  if b then if E i z then Real.exp s else 0 else 1

def happens (E : Grid m n r → Z → Prop) (a : Grid m n r → Bool) (z : Z) :=
  ∀ i, a i = true → E i z

omit [NeZero m] [NeZero n] [NeZero r] [Fintype Z] in
theorem patch_wager (s : ℝ) (E : Grid m n r → Z → Prop) (a : Grid m n r → Bool) (z : Z) :
    patch (wager s E) a z =
      if happens E a z then Real.exp (s*(univ.filter (fun i => a i = true)).card) else 0 := by
  by_cases h : happens E a z
  · have he (i : Grid m n r) : wager s E i (a i) z = if a i then Real.exp s else 1 := by
      by_cases hi : a i = true
      · simp [wager,hi,h i hi]
      simp [wager,hi]
    simp only [patch,he,← prod_filter,prod_const,ite_eq_left h]
    rw [mul_comm,Real.exp_nat_mul]
  rw [ite_eq_right h]
  unfold happens at h
  push Not at h
  obtain ⟨i,hi,he⟩ := h
  exact prod_eq_zero (mem_univ i) (by simp [wager,hi,he])

end XY.Square.Facet
