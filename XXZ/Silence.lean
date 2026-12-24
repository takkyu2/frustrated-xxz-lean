module

public import XXZ.StationaryRead
public import XXZ.SkewZero

/-!
# Equivalence of zero residual weight and vanishing of weak stationary overlaps
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator


open Expansion

variable {t K μ a b c : ℝ} {w : Observer} {ω : State} {A B : Spot} {G : BulkOp}

open Polynomial Spectral

variable {p q : P} {r M R ε : ℝ}

variable {d : Bool}

variable {C : Spot}

variable {F : ℕ → Spot}

theorem residue_probe (hw : Minimizes t K μ ω) (ha : Drive d A) (hf : Cheap t K μ ω F)
    (hc : 0 ≤ c) (hb : ∀ n, size t K μ ω (F n) ≤ c)
    (hl : Tendsto (fun n => dot t K μ ω A (F n)) atTop (𝓝 r)) :
    r^2 ≤ residue t K μ A ω * (c+1) := by
  have hp : 0 < c+1 := by positivity
  rw [← div_le_iff₀ hp]
  refine ge_of_tendsto (residue_limit hw ha.patch) (Eventually.of_forall fun n =>
    (ha.realizes hw).stationary_lower (full_positive hw ha.patch) ?_ n)
  intro p
  have hk := (stationary_read hw ha.patch hf p hl).pow 2
  have hh : (p.eval 0 * r)^2 ≤ full t K μ ω A (p^2) * (c+1) := by
    apply le_of_tendsto hk
    refine Eventually.of_forall fun i => ?_
    have hw' := ha.patch.act t K μ p
    rw [← size_act _ _ _ _ _ _ hw ha.patch]
    exact (dot_cs hw hw' (hf.patch i)).trans
      (mul_le_mul_of_nonneg_left (add_le_add_left (hb i) _) (size_nn hw hw'))
  rw [div_mul_eq_mul_div,div_le_iff₀ hp,mul_comm (r^2),← mul_pow]
  exact hh

theorem silent_iff (hw : Minimizes t K μ ω) (ha : Drive d A) :
    Silent t K μ ω A ↔ residue t K μ A ω = 0 := by
  refine ⟨fun h => h.residue_eq hw ha,fun h => Selection.silent_criterion hw ha.patch ?_⟩
  intro F hf y hy
  obtain ⟨c,hc,hb⟩ := hf.bound
  have he := residue_probe hw ha hf hc hb hy
  rw [h,zero_mul] at he
  exact sq_eq_zero_iff.mp (le_antisymm he (sq_nonneg _))


end XY.Square.Pulse
