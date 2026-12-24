module

public import XXZ.FacetGram

/-!
# A linear Schwarz bound that propagates through maximizing reflections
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

variable {Y Z : Type} {f : Y → Y → ℝ} [Fintype Y]

def form (f : Y → Y → ℝ) (g h : Y → ℝ) := ∑ x, ∑ y, f x y * (g x * h y)

theorem rank (p g h : Y → ℝ) :
    form (fun x y => p x * p y) g h = (∑ x, p x * g x) * (∑ y, p y * h y) := by
  rw [form,Finset.sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  exact sum_congr rfl fun y _ => by ring

theorem form_limit {a : ℕ → Y → Y → ℝ} (he : ∀ x y, Tendsto (fun i => a i x y)
    atTop (𝓝 (f x y))) (g h : Y → ℝ) :
    Tendsto (fun i => form (a i) g h) atTop (𝓝 (form f g h)) :=
  tendsto_finsetSum _ fun x _ => tendsto_finsetSum _ fun y _ => (he x y).mul_const _

theorem Good.means (hf : Good f) (g h : Y → ℝ) :
    2 * form f g h ≤ form f g g + form f h h := by
  induction hf with
  | atom p =>
    simp only [rank]
    nlinarith [sq_nonneg ((∑ x, p x * g x) - (∑ y, p y * h y))]
  | add _ _ ih ik =>
    simp only [form,add_mul,sum_add_distrib] at *
    linarith
  | @scale s f hs _ ih =>
    have he (a b : Y → ℝ) : form (fun x y => s * f x y) a b = s * form f a b := by
      simp only [form,Finset.mul_sum,mul_assoc]
    rw [he,he,he]
    linarith only [mul_le_mul_of_nonneg_left ih hs]
  | lim _ he ih =>
    exact le_of_tendsto_of_tendsto ((form_limit he g h).const_mul _)
      ((form_limit he g g).add (form_limit he h h)) (Eventually.of_forall ih)

def split (p : (Y × Y) ≃ Z) (f : Z → ℝ) := Good (fun x y => f (p (x,y)))

theorem split.bound [Fintype Z] {p : (Y × Y) ≃ Z} {w : Z → ℝ}
    (hw : split p w) (g h : Y → ℝ) (F S T : Z → ℝ)
    (hf : ∀ x y, F (p (x,y)) = g x * h y) (hs : ∀ x y, S (p (x,y)) = g x * g y)
    (ht : ∀ x y, T (p (x,y)) = h x * h y) :
    2 * ∑ z, w z * F z ≤ (∑ z, w z * S z) + ∑ z, w z * T z := by
  rw [← Equiv.sum_comp p,← Equiv.sum_comp p (fun z => w z * S z),
    ← Equiv.sum_comp p (fun z => w z * T z)]
  simp only [Fintype.sum_prod_type,hf,hs,ht]
  exact Good.means hw g h

end XY.Square.Facet
