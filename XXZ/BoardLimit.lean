module

public import XXZ.BoardTest

/-!
# Passing to the analytic limit of the staggered response tests
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

namespace Axis

open Disk Neel Time CellOrder

variable {X : Type} [Fintype X] {L : ℕ} {U : Op (Site L)}
  {t K a b c s r ε δ : ℝ} {x y : Cell} {A B : Spot}
  {w : Observer} {ω η : State} {V : State → ℝ}

variable {F H : State → ℝ}


theorem Test.envelope (h : Test t K V) (ht : 0 ≤ t) (hk : 2*t < K) :
    Ray.Envelope (support t K V) := by
  let e (n : ℕ) := 1/((n:ℝ)+1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose F b c hc hl hv using fun n => h (e n) (by unfold e; positivity)
  let G (n : ℕ) (ω : State) := F n ω - densityEnergy 0 (b n) (2*b n) ω
  let g (n : ℕ) (x : ℝ) := support t K (G n) x + c n
  have hg (n) : Ray.Envelope (g n) := offset_envelope (support_test ht hk (hc n) (hl n) (b n)) _
  have hG (n) : OnFace t K (G n) := ContinuousOn.sub (hc n) (continuous_densityEnergy ..).continuousOn
  have hd (n : ℕ) (x : ℝ) : |g n x - support t K V x| ≤ e n := by
    obtain ⟨ω,hw,hh,_⟩ := support_max (hG n) x
    obtain ⟨η,hη,hy,_⟩ := support_max h.cont x
    have hu := support_le h.cont hw x
    have hm := support_le (hG n) hη x
    unfold g G at *
    rw [abs_le]
    constructor
    · linarith only [hy,hm,(abs_le.mp (hv n _ hη.2)).1]
    linarith only [hh,hu,(abs_le.mp (hv n _ hw.2)).2]
  refine Ray.Envelope.limit (l := atTop) hg (fun x _ => ?_) ?_
  · exact tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun n => hd n x) he)
  intro R hr
  refine ⟨support t K V 0 + R + 1,?_⟩
  filter_upwards [he.eventually (gt_mem_nhds zero_lt_one)] with n hn x hx hR
  have hu := support_sub h.cont x 0
  rw [sub_zero,abs_of_pos hx] at hu
  linarith only [hu,hR,hn,(abs_le.mp (hd n x)).2]

end Axis

end XY.Square.Pulse
