module

public import XXZ.CrownWinding

/-!
# Product of hyperbolic cosines over the winding components
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Crown

open Walls Finset Matrix NormedSpace
open scoped Matrix.Norms.Operator

variable {t K h β a c C ρ : ℝ} {L R : ℕ}

variable {σ τ : Config (Site L)} {e : Edge L}


variable {n : ℕ} [NeZero n] (ho : 2 ∣ L+3) (u : Story L n)

def twist (ho : 2 ∣ L+3) (a : ℝ) (u : Story L n) :=
  ∏ r : Component u, Real.cosh (a * winding ho u r 0)

theorem closed_gift (h β : ℝ) (f : Component u → Bool) :
    gift h β (paint ho (color u f)) =
      ∏ r, Real.exp (β*h/2 * winding ho u r 0 * spin (f r)) := by
  rw [gift,← Real.exp_sum]
  have he := sign_expand ho u f 0
  push_cast at he
  simp_rw [mul_assoc (β*h/2)]
  rw [← Finset.mul_sum,← he]
  ring_nf

theorem bool_sum (X : Type) [Fintype X] (f : X → Bool → ℝ) :
    (∏ x, ∑ b, f x b) = ∑ v : Config X, ∏ x, f x (v x) :=
  Fintype.prod_sum f

theorem ink_twist (h β : ℝ) :
    ink h β u = 2^pieces u * twist ho (β*h/2) u := by
  rw [ink_sum ho]
  simp_rw [closed_gift]
  refine (bool_sum _ (fun r : Component u => fun b : Bool =>
    Real.exp (β*h/2 * winding ho u r 0 * spin b))).symm.trans ?_
  rw [twist,pieces,Nat.card_eq_fintype_card,← card_univ,← prod_const,← prod_mul_distrib]
  refine prod_congr rfl fun r _ => ?_
  simp [spin,Real.cosh_eq]
  ring

theorem tiled_twist (h β t K : ℝ) (n : ℕ) [NeZero n] :
    tiled t K h β L n = ∑ v : Story L n,
      weight t K (Disk.dt n * β) v * twist ho (β*h/2) v := by
  rw [tiled_eq]
  simp_rw [ink_twist ho,weight,mul_assoc]

theorem twist_one (a : ℝ) (hz : ∀ r : Component u, winding ho u r 0 = 0) :
    twist ho a u = 1 := by simp [twist,hz]

theorem one_le_twist (a : ℝ) : 1 ≤ twist ho a u :=
  Finset.one_le_prod₀ (fun _ _ => Real.one_le_cosh _)

end XY.Square.Crown
