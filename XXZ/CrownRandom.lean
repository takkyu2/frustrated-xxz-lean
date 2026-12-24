module

public import XXZ.CrownComponents

/-!
# Random cluster normalization and the colored exponential moment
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


variable {n : ℕ} [NeZero n]

instance componentFinite (u : Story L n) : Fintype (Component u) := Fintype.ofFinite _

theorem ink_sum (ho : 2 ∣ L+3) (h β : ℝ) (u : Story L n) :
    ink h β u = ∑ f : Component u → Bool, gift h β (paint ho (color u f)) := by
  rw [ink_eq ho,← Finset.sum_filter]
  symm
  refine Fintype.sum_equiv (colors u) _ (fun v => gift h β (paint ho v.val)) (fun f => rfl) |>.trans ?_
  exact (Finset.sum_subtype (p:=Valid u) (univ.filter (Valid u)) (fun v => by simp)
    (fun v => gift h β (paint ho v))).symm

theorem ink_zero (ho : 2 ∣ L+3) (β : ℝ) (u : Story L n) :
    ink 0 β u = (2:ℝ)^pieces u := by
  rw [ink_sum ho]
  simp [pieces,gift,Nat.card_eq_fintype_card]

def weight (t K δ : ℝ) (u : Story L n) := price t K δ u * 2^pieces u

theorem weight_pos (ht : 0 < t) (hk : 2*t < K) (hp : 0 < β) (u : Story L n) :
    0 < weight t K β u := mul_pos (price_pos ht hk hp u) (by positivity)

theorem normalizer (ho : 2 ∣ L+3) (t K β : ℝ) (n : ℕ) [NeZero n] :
    tiled t K 0 β L n = ∑ u : Story L n, weight t K (Disk.dt n * β) u := by
  rw [tiled_eq]
  simp only [ink_zero ho,weight]

end XY.Square.Crown
