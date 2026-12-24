module

public import XXZ.TorWord

/-!
# Normalization of every first-moment coefficient in a ground number eigenvector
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

theorem transverse_coeff (ht : 0 < t) (hg : Ground t K (2*K) L ψ)
    (a : Bool) (i : Site L) :
    (ev ψ (hop i (i+project L (step a)))).re = 2*Cx (inBox L ψ) := by
  have hi : UniformWave ψ := hg.invariant ht
  rw [hi.hop_ev,cBox_project,Cx,← hg.axis_eq ht a,axisPair]
  ring

theorem both_orders (ht : 0 < t) (hg : Ground t K (2*K) L ψ)
    (a : Bool) (i : Site L) :
    (ev ψ (hop i (i+project L (step a)) + hop (i+project L (step a)) i)).re =
      4*Cx (inBox L ψ) := by
  rw [ev_add,← hop_adj i (i+project L (step a)),ev_adjoint,Complex.add_re,Complex.conj_re,
    transverse_coeff ht hg]
  ring

theorem charged_pair (hn : HasCount m ψ) (a : Bool) (i j : Site L) :
    ev ψ (ladder i a * ladder j a) = 0 := by
  have he := hn.neutral [(i,a),(j,a)] (by cases a <;> norm_num [diff])
  simpa [pureMoments] using he

theorem skew_coeff (ht : 0 < t) (hg : Ground t K (2*K) L ψ)
    (hn : HasCount m ψ) (a : Bool) (i : Site L) :
    (ev ψ (Instrument.skewY i * Instrument.skewY (i+project L (step a)))).re = -Cx (inBox L ψ) := by
  have he := both_orders ht hg a i
  have hr := ladder_commute (neighbor_ne L i a) false true
  rw [ev_add,Complex.add_re,hop,hop,← hr] at he
  simp only [Instrument.skewY,Matrix.smul_mul,Matrix.mul_smul,Matrix.mul_sub,Matrix.sub_mul,
    ev_smul,ev_sub,Complex.re_ofReal_mul,Complex.sub_re,charged_pair hn,Complex.zero_re]
  linarith

theorem vertical_coeff (ht : 0 < t) (hg : Ground t K (2*K) L ψ)
    (a : Bool) (i : Site L) :
    (ev ψ (spinZ i * spinZ (i+project L (step a)))).re = -Cz (inBox L ψ) := by
  have hi : UniformWave ψ := hg.invariant ht
  rw [z_read hi hg.1,← z_step ht hg a,checker,checkerCorr,diag hi,diag hi,
    stagger_zero,stagger_step]
  ring

theorem x_step (ht : 0 < t) (hg : Ground t K (2*K) L ψ)
    (hn : HasCount m ψ) (a : Bool) : transverseKernel (inBox L ψ) (step a) = Cx (inBox L ψ) := by
  have hi : UniformWave ψ := hg.invariant ht
  have he := both_orders ht hg a 0
  rw [ev_add,Complex.add_re,hop,hop,← ladder_commute (neighbor_ne L 0 a) false true] at he
  rw [transverseKernel]
  simp only [← two_letters hi 0,charged_pair hn,Complex.add_re,Complex.zero_re]
  linarith

end Momentum

end XY.Square
