module

public import J1J2.BlendSpan

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Blend

variable {I : Type} [Fintype I] {K g c d e f : ℝ} {ω : State}

/-- The side lengths may increase arbitrarily slowly and the couplings
may vary with the box. A fixed three-by-three window supplies the
coboundedness needed for the real-valued liminf. -/
theorem Chart.sequence (p : Chart.Proofs) {N : ℕ → ℕ} {φ : ∀ n, Wave (Site (N n))} {u v : ℕ → ℝ}
    (hN : Tendsto N atTop atTop)
    (h : ∀ n, Even (N n+3) ∧ 0 ≤ u n ∧ u n ≤ 19/25 ∧ 0 ≤ v n ∧
      v n ≤ frontier (u n) ∧ TorusGround (1/2) (u n) (v n) (φ n)) :
    1/5000 ≤ liminf (fun n => TorusWindow.magnet false (φ n)) atTop := by
  obtain ⟨M,hM⟩ := bounded_compact.bddAbove_image
    (((boxMoment_cont false 0).comp twist_continuous).continuousOn)
  have hle (n : ℕ) : TorusWindow.magnet false (φ n) ≤ M := by
    obtain ⟨hl,hk,hu,hg,hv,hw⟩ := h n
    have hp : 0 < Instrument.weight false (1/2) (u n) := by norm_num [Instrument.weight]
    exact (TorusWindow.window_bounds hl (by norm_num : (0:ℝ) < 1/2) hk hg
      ((Blend.range hk hv).trans_lt (by norm_num)) hp hw (Nat.zero_le _)).1.trans
        (hM ⟨_,mem_bounded.mpr (inBox_bound hw.1),rfl⟩)
  refine le_of_forall_pos_le_add fun ε he => sub_le_iff_le_add.mp ?_
  apply le_liminf_of_le (isCoboundedUnder_ge_of_le atTop hle)
  filter_upwards [hN.eventually (Chart.boxes p he)] with n hn
  obtain ⟨hl,hk,hu,hg,hv,hw⟩ := h n
  exact (hn hl _ _ hk hu hg hv _ hw).2

end Blend
end FrustratedXXZ
