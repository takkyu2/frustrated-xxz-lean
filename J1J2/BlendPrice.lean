module

public import J1J2.BlendStamp

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Blend

variable {I : Type} [Fintype I] {K g c d e f : ℝ} {ω : State}

open Diamond Stencil TorusFee


def Affordable (p : Test) := ∀ {K g : ℝ} {ω : State},
  0 ≤ K → 0 ≤ g → Minimizer (1/2) K g ω →
  0 ≤ p.trial.excess K g (cNN ω) (dNN ω) (cDiag ω) (dDiag ω)

def Stamp.BaseBound (s : Stamp) := ∀ {K g : ℝ} {ω : State},
    0 ≤ K → K ≤ 1 → 0 ≤ g → g ≤ 1/3 →
    Minimizer (1/2) K g ω → Balanced ω → XY.Symmetric ω →
    short s.q (cNN ω) (cDiag ω) +
      s.lower (cNN ω) (dNN ω) (cDiag ω) (dDiag ω) - s.mu * bx ω ≤
      s.fee.bill K g (cNN ω) (dNN ω) (cDiag ω) (dDiag ω) / 4 + 0.000001

def Stamp.point (s : Stamp) (k g w : ℤ) : Point := ⟨k,g,s.card w⟩

theorem Stamp.exclusion {s : Stamp} (ha : Affordable s.p)
    (hc : s.BaseBound) (hmu : 0 < s.mass) (hm : 0 ≤ s.m)
    (k r l : ℤ) (hl : 0 < l) :
    Excludes s.beta (s.point k r l) := by
  intro K g ω hk hu hg hv hw hb hs ht
  have hp := hc hk hu hg hv hw hb hs
  have hy : 0 < s.mu := div_pos (by exact_mod_cast hmu) (by norm_num)
  have hm' : (0:ℝ) ≤ (s.m:ℝ) / 10000000 := div_nonneg (by exact_mod_cast hm) (by norm_num)
  have ht' : s.estimate K g (cNN ω) (dNN ω) (cDiag ω) (dDiag ω) < 0 := by
    unfold estimate
    linarith only [mul_nonneg hm' (ha hk hg hw),mul_lt_mul_of_pos_left ht hy,hp]
  rw [deficit,point]
  dsimp only
  rw [s.expand (by linarith only [hv])]
  have hg' : 0 < 1-2*g := by linarith only [hv]
  exact mul_neg_of_pos_of_neg (by positivity) ht'

def PlainBound (s : Stamp) := ∀ {K g : ℝ} {ω : State},
    0 ≤ K → K ≤ 1 → 0 ≤ g → g ≤ 1/3 →
    Minimizer (1/2) K g ω → Balanced ω →
    s.q.readout (Harmonic.mean (transverseKernel ω))/10000000000 - s.mu*bx ω ≤
      s.fee.bill K g (cNN ω) (dNN ω) (cDiag ω) (dDiag ω) / 4 + 0.000001

theorem plain {s : Stamp} {l : List (Sector.Link 13)} {a : Fold.Prices}
    (h : PlainBound s) (hf : s.t.Checks s.q l a) (ha : Accepted l a) :
    s.BaseBound := by
  intro K g ω hk hu hg hv hw hb _
  have hp := h hk hu hg hv hw hb
  have he := hf.control ha hw.1 hb
  rw [trace_eq s.q hw.1 hb] at hp
  exact le_trans (sub_le_sub (add_le_add le_rfl he) le_rfl) hp

end Blend
end FrustratedXXZ
