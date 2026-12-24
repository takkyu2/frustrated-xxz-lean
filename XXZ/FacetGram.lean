module

public import XXZ.FacetSpace

/-!
# Real Gram kernels and the reflection Schwarz inequality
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

inductive Good {Y : Type} : (Y → Y → ℝ) → Prop where
  | atom (p : Y → ℝ) : Good (fun x y => p x * p y)
  | add {f g : Y → Y → ℝ} : Good f → Good g → Good (fun x y => f x y + g x y)
  | scale {s : ℝ} {f : Y → Y → ℝ} : 0 ≤ s → Good f → Good (fun x y => s * f x y)
  | lim {f : ℕ → Y → Y → ℝ} {g : Y → Y → ℝ} : (∀ n, Good (f n)) →
    (∀ x y, Tendsto (fun n => f n x y) atTop (𝓝 (g x y))) → Good g

variable {Y Z : Type} {f g : Y → Y → ℝ}

theorem Good.mul (hf : Good f) (hg : Good g) : Good (fun x y => f x y * g x y) := by
  induction hf with
  | atom p =>
    induction hg with
    | atom q =>
      convert Good.atom (fun x => p x * q x) using 1
      funext x y
      ring
    | add _ _ ih ik => simp only [mul_add]; exact ih.add ik
    | @scale s _ hs _ ih =>
      simp only [← mul_assoc,mul_comm _ s]
      convert ih.scale hs using 1
      funext x y
      ring
    | lim _ ht ih => exact Good.lim ih (fun x y => tendsto_const_nhds.mul (ht x y))
  | add _ _ ih ik => simp only [add_mul]; exact ih.add ik
  | scale hs _ ih => simp only [mul_assoc]; exact ih.scale hs
  | lim _ ht ih => exact Good.lim ih fun x y => (ht x y).mul tendsto_const_nhds

theorem Good.comp (hf : Good f) (p : Z → Y) : Good (fun x y => f (p x) (p y)) := by
  induction hf with
  | atom q => exact Good.atom fun z => q (p z)
  | add _ _ ih ik => exact ih.add ik
  | scale hs _ ih => exact ih.scale hs
  | lim _ ht ih => exact Good.lim ih (fun x y => ht (p x) (p y))

theorem Good.prod {E : Type} (f : E → Y → Y → ℝ) (s : Finset E) (hf : ∀ i ∈ s, Good (f i)) :
    Good (fun x y => ∏ i ∈ s, f i x y) := by
  induction s using Finset.induction_on with
  | empty => simpa using Good.atom (fun _ : Y => 1)
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (hf i (mem_insert_self ..)).mul (ih fun j hj => hf j (mem_insert_of_mem hj))

theorem Good.sum {E : Type} (f : E → Y → Y → ℝ) (s : Finset E) (hf : ∀ i ∈ s, Good (f i)) :
    Good (fun x y => ∑ i ∈ s, f i x y) := by
  induction s using Finset.induction_on with
  | empty => simpa using Good.atom (fun _ : Y => 0)
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (hf i (mem_insert_self ..)).add (ih fun j hj => hf j (mem_insert_of_mem hj))

end XY.Square.Facet
