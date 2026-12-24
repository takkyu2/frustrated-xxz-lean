module

public import J1J2.CuspRoute

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch Matrix Finset

namespace CuspBound

open Cusp Time Expansion Selection Pulse.Iso Neel
open scoped ComplexOrder

variable {η : State} {i j k : Cell} {b d : Bool} {y z : ℝ}
variable {s : Series (1/2) 1 (2*1) η}

/-- Propagate any quantitative inverse estimate from the displacement
found inside the window down to an actual nearest-neighbor edge. -/
theorem transport (h : Top (1/2) η) (hr : 81/10000 ≤ radiusSq)
    (a : ℕ → ℝ) (h₀ : a 0 ≤ 1/30000) (ha : Antitone a)
    (hd : ∀ n : ℕ, n < 369 → ∀ (j : Cell) (b : Bool), 0 ≠ j →
      a n ≤ signal η (j+step b) → a (n+1) ≤ signal η j) :
    a 369 ≤ Cusp.bonus η := by
  obtain ⟨s,_⟩ := source h
  have aux (m : ℕ) (x : Cell) (hx : steps x = m+1)
      (n : ℕ) (hn : n + m ≤ 369) (hw : a n ≤ signal η x) : a 369 ≤ Cusp.bonus η := by
    induction m generalizing x n with
    | zero => exact (ha (by omega : n ≤ 369)).trans (hw.trans (one_edge s h.1.1 hx))
    | succ m ih =>
      obtain ⟨j,b,hj,he,hb⟩ := predecessor (x:=x) (by omega)
      refine ih j (by omega) (n+1) (by omega) (hd n (by omega) j b hj ?_)
      rcases hb with rfl|hb
      · exact hw
      rw [← hb,even h.1.1 x]
      exact hw
  obtain ⟨x,hx,hp⟩ := somewhere h hr
  have hn : 0 < steps x := by
    by_contra! hn
    have he : x = 0 := by
      unfold steps at hn
      apply Prod.ext <;> simp only [Prod.fst_zero,Prod.snd_zero] <;> omega
    rw [he,origin s] at hp
    norm_num at hp
  exact aux (steps x - 1) x (by omega) 0 (by omega) (h₀.trans hp.le)

def iterateFloor : ℕ → ℝ
  | 0 => 1/30000
  | n+1 => (iterateFloor n)^2 / 80621568

theorem coarse (n : ℕ) : 0 < iterateFloor n ∧ iterateFloor n ≤ 1 := by
  induction n with
  | zero => norm_num [iterateFloor]
  | succ n ih =>
    rw [iterateFloor]
    exact ⟨by have := ih.1; positivity, by nlinarith only [ih.1,ih.2]⟩

theorem coarse_bonus (h : Top (1/2) η) (hr : 81/10000 ≤ radiusSq) :
    iterateFloor 369 ≤ Cusp.bonus η := by
  obtain ⟨s,hs⟩ := source h
  apply transport h hr iterateFloor le_rfl
  · apply antitone_nat_of_succ_le
    intro n
    rw [iterateFloor]
    obtain ⟨hp,hu⟩ := coarse n
    nlinarith only [hp,hu]
  intro n _ j b hj he
  rw [iterateFloor]
  exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (coarse n).1.le he 2)
    (by norm_num : (0:ℝ) ≤ 80621568)).trans (adjacent hs h.1.1.1 hj b)

end CuspBound
end FrustratedXXZ
