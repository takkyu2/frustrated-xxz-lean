module

public import J1J2.SlantAverage
public import J1J2.CuspBonus

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ.Slant

open XY XY.Square XY.Square.Instrument XY.Square.Switch Neel Finset Matrix

variable {ω η : State} {k : Cell → ℝ} {I O : Type} [Fintype I] [Fintype O]

open CuspBound

/-- Pass an inverse estimate from a diagonal tile back to an actual
nearest-neighbor bond. All distances here are measured in axial steps. -/
theorem walk (h : Top (1/2) η) (hr : 81/10000 ≤ radiusSq)
    (a : ℕ → ℝ) (h₀ : a 0 ≤ (1/2:ℝ)^14) (ha : Antitone a)
    (hd : ∀ n : ℕ, n < 106 → ∀ (j : Cell) (b : Bool), 0 ≠ j →
      a n ≤ signal η (j+step b) → a (n+1) ≤ signal η j) :
    a 106 ≤ Cusp.bonus η := by
  rcases le_total (Cusp.bonus η) (1/10000) with hb|hb
  · obtain ⟨s,_⟩ := source h
    have aux (m : ℕ) (x : Cell) (hx : steps x = m+1)
        (n : ℕ) (hn : n + m ≤ 106) (hw : a n ≤ signal η x) : a 106 ≤ Cusp.bonus η := by
      induction m generalizing x n with
      | zero => exact (ha (by omega : n ≤ 106)).trans (hw.trans (one_edge s h.1.1 hx))
      | succ m ih =>
        obtain ⟨j,b,hj,he,hr'⟩ := predecessor (x:=x) (by omega)
        refine ih j (by omega) (n+1) (by omega) (hd n (by omega) j b hj ?_)
        rcases hr' with rfl|hr'
        · exact hw
        rw [← hr',CuspBound.even h.1.1 x]
        exact hw
    obtain ⟨x,hx,hp⟩ := nearby h hr hb
    have hn : 0 < steps x := by
      by_contra! hn
      have he : x = 0 := by
        unfold steps at hn
        apply Prod.ext <;> simp only [Prod.fst_zero,Prod.snd_zero] <;> omega
      rw [he,origin s] at hp
      norm_num at hp
    exact aux (steps x - 1) x (by omega) 0 (by omega) (h₀.trans hp.le)
  exact (ha (by decide : 0 ≤ 106)).trans (h₀.trans ((by norm_num : (1/2:ℝ)^14 ≤ 1/10000).trans hb))

end FrustratedXXZ.Slant
