module

public import XXZ.TorOsc

/-!
# Pointwise structure-factor domination, valid without dividing by the soft mode
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Momentum

open Finset Real

open Matrix Instrument Pulse.Axis

variable {L : ℕ} {p : Site L} {t K r s d A B : ℝ} {ψ : Wave (Site L)} {q : Bool}
  {u v : Site L → ℝ}

variable {m : ℤ} {ω : State}

theorem result (hl : Even (L+3)) (ht : 0 < t) (hk : 0 ≤ K)
    (hg : Ground t K (2*K) L ψ) (hn : HasCount m ψ) (q : Bool)
    (hj : 0 < Instrument.weight q t K) :
    Profile (structureFactor q ψ) (kernel q (inBox L ψ))
      (offset q t K (inBox L ψ) / Instrument.weight q t K)
      (slope q t K (inBox L ψ) / Instrument.weight q t K) := by
  refine ⟨structure_nonneg q ψ,words hl (hg.invariant ht) hg.1 q,?_⟩
  intro p
  have he := cost hl ht.le hk hg q p
  rw [first_sum hl ht hg hn,strength,lap] at he
  rw [div_mul_eq_mul_div,← add_div,le_div_iff₀ hj]
  apply le_of_mul_le_mul_left _ (volume_pos L)
  linarith only [he]

theorem kernel_cont (q : Bool) : Continuous (kernel q) := by
  unfold kernel
  cases q <;> simp only [ite_true,Bool.false_eq_true,ite_false]
  · unfold transverseKernel
    fun_prop
  unfold checker checkerCorr joint corr
  fun_prop

theorem offset_cont (q : Bool) (t K : ℝ) : Continuous (offset q t K) := by
  unfold offset
  cases q <;> simp only [ite_true,Bool.false_eq_true,ite_false] <;>
    unfold Cx G corr <;> try fun_prop
  unfold Cz checker checkerCorr corr joint
  fun_prop

theorem slope_cont (q : Bool) (t K : ℝ) : Continuous (slope q t K) := by
  unfold slope
  cases q <;> simp only [ite_true,Bool.false_eq_true,ite_false] <;>
    unfold Cx G corr <;> try fun_prop
  unfold Cz checker checkerCorr corr joint
  fun_prop

end Momentum

end XY.Square
