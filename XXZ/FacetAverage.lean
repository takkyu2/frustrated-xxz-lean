module

public import XXZ.FacetCopy

/-!
# Reflection of block labels in the full finite sum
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

variable {Y D Z V : Type} [Fintype Y] (q : Face Y) (p : V × V ≃ Z)

def patch (H : Y → D → Z → ℝ) (a : Y → D) (w : Z) := ∏ i, H i (a i) w

def panel (q : Face Y) (G : q.Half → D → V → ℝ) (a : Y → D) (b : Bool) (x : V) :=
  ∏ i, G i (a (q.pair (i,b))) x

def Fits (q : Face Y) (p : V × V ≃ Z) (H : Y → D → Z → ℝ) (G : q.Half → D → V → ℝ) :=
  ∀ (i : q.Half) (c : D) (x y : V),
    H i.val c (p (x,y)) = G i c x ∧ H (q.rev i.val) c (p (x,y)) = G i c y

variable {q p} {H : Y → D → Z → ℝ} {G : q.Half → D → V → ℝ}

theorem Fits.mul (hf : Fits q p H G) (a : Y → D) (x y : V) :
    patch H a (p (x,y)) = panel q G a false x * panel q G a true y := by
  rw [patch,q.prod_pairs]
  congr 1
  · exact prod_congr rfl fun i _ => (hf i _ x y).1
  exact prod_congr rfl fun i _ => (hf i _ x y).2

theorem panel_copy (b c : Bool) (a : Y → D) (x : V) :
    panel q G (q.clone b a) c x = panel q G a b x := by
  simp only [panel,Face.clone_at]

def Balanced (q : Face Y) (f : (Y → D) → ℝ) :=
  ∀ a, 2 * f a ≤ f (q.clone false a) + f (q.clone true a)

def score [Fintype Z] (w : Z → ℝ) (H : Y → D → Z → ℝ) (a : Y → D) :=
  ∑ z, w z * patch H a z

theorem Fits.balance [Fintype V] [Fintype Z] {w : Z → ℝ}
    (hf : Fits q p H G) (hw : split p w) : Balanced q (score w H) := by
  intro a
  exact hw.bound (panel q G a false) (panel q G a true) _ _ _
    (hf.mul a) (fun x y => by rw [hf.mul,panel_copy,panel_copy])
      (fun x y => by rw [hf.mul,panel_copy,panel_copy])

omit [Fintype Y] in
theorem Balanced.best {f : (Y → D) → ℝ} (hf : Balanced q f)
    {a : Y → D} (ha : ∀ b, f b ≤ f a) (c : Bool) : ∀ b, f b ≤ f (q.clone c a) := by
  intro b
  cases c <;> linarith only [hf a,ha (q.clone true a),ha (q.clone false a),ha b]

end XY.Square.Facet
