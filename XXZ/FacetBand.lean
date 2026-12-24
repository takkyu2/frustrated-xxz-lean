module

public import XXZ.FacetFill

/-!
# Spreading a full column of labels at a maximum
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

variable {m : ℕ} [NeZero m] {Y Z D : Type}

def band (e : Y ≃ Fin m × Z) (q : Face (Fin m)) : Face Y where
  left i := q.left (e i).1
  rev i := e.symm (q.rev (e i).1,(e i).2)
  inv i := by simp [q.inv _]
  swap i := by simp [q.swap]

def restrict (e : Y ≃ Fin m × Z) (b : Fin m → Z → D) : Y → D :=
  fun i => b (e i).1 (e i).2

omit [NeZero m] in
theorem restrict_clone (e : Y ≃ Fin m × Z) (q : Face (Fin m)) (b : Fin m → Z → D) :
    restrict e (q.clone false b) = (band e q).clone false (restrict e b) := by
  funext i
  by_cases h : q.left (e i).1
  · rw [Face.clone_left (band e q) _ h,restrict,Face.clone_left _ _ h]
    rfl
  rw [Face.clone_flip (band e q) _ h]
  simp only [restrict,Face.clone_flip _ _ h,band,Equiv.apply_symm_apply]

theorem sweep (e : Y ≃ Fin m × Z) (hm : Even m) {f : (Y → D) → ℝ}
    (h : ∀ u, Balanced (band e (fold hm u)) f)
    (b : Y → D) (hb : ∀ a, f a ≤ f b) (u : Fin m) :
    ∀ a, f a ≤ f (fun i => b (e.symm (u,(e i).2))) := by
  let P (v : Fin m → Z → D) := ∀ a, f a ≤ f (restrict e v)
  have hc (u v) (hv : P v) : P ((fold hm u).clone false v) := by
    rw [show P ((fold hm u).clone false v) =
      (∀ a, f a ≤ f (restrict e ((fold hm u).clone false v))) from rfl,restrict_clone]
    exact (h u).best hv false
  have hd : P (fun i j => b (e.symm (i,j))) := by
    have he : restrict e (fun i j => b (e.symm (i,j))) = b := by funext i; simp [restrict]
    unfold P
    rwa [he]
  exact fill hm P hc _ hd u

end XY.Square.Facet
