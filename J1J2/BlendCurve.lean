module

public import J1J2.BlendRegion

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Blend

variable {I : Type} [Fintype I] {K g c d e f : ℝ} {ω : State}

def frontier (K : ℝ) : ℝ :=
  min (0.305 - 0.32*K) (min (0.31 - 0.34*K) (min (0.34 - 0.4*K)
    (min (0.448 - 0.58*K) (763/1500 - 2/3*K))))

/-- The two adjacent segments through (2/3,3/50) have equal slope. -/
def requested (K : ℝ) : ℝ :=
  if K ≤ 1/4 then 0.305 - 0.32*K
  else if K ≤ 1/2 then 0.31 - 0.34*K
  else if K ≤ 3/5 then 0.34 - 0.4*K
  else if K ≤ 7/10 then 0.46 - 0.6*K
  else if K ≤ 18/25 then 0.565 - 0.75*K
  else if K ≤ 37/50 then 0.385 - 0.5*K
  else if K ≤ 3/4 then 0.6625 - 0.875*K
  else 0.325 - 0.425*K

theorem within (hu : K ≤ 19/25) : requested K ≤ frontier K := by
  simp only [requested,frontier,le_min_iff]
  split_ifs <;> repeat' constructor
  all_goals linarith

theorem range (hk : 0 ≤ K) (hg : g ≤ frontier K) : g ≤ 61/200 := by
  exact (le_min_iff.mp hg).1.trans (by linarith only [hk])

theorem frontier_continuous : Continuous frontier := by unfold frontier; fun_prop

theorem compact : IsCompact {p : ℝ × ℝ |
     0 ≤ p.1 ∧ p.1 ≤ 19/25 ∧ 0 ≤ p.2 ∧ p.2 ≤ frontier p.1} := by
  have hc : IsClosed {p : ℝ × ℝ |
       0 ≤ p.1 ∧ p.1 ≤ 19/25 ∧ 0 ≤ p.2 ∧ p.2 ≤ frontier p.1} :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_fst continuous_const).inter
        ((isClosed_le continuous_const continuous_snd).inter
          (isClosed_le continuous_snd (frontier_continuous.comp continuous_fst))))
  apply ((isCompact_Icc (a:=(0:ℝ)) (b:=19/25)).prod
    (isCompact_Icc (a:=(0:ℝ)) (b:=61/200))).of_isClosed_subset hc
  rintro p ⟨hl,hu,hg,ha⟩
  exact ⟨⟨hl,hu⟩,hg,range hl ha⟩

end Blend
end FrustratedXXZ
