module

public import XXZ.SourceGap
public import XXZ.PlateauModel

/-!
# Partition functions and the finite-volume Peierls inequality
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Heat

open Matrix Finset
open scoped Matrix.Norms.L2Operator

variable {t K μ β r h : ℝ} {L M N : ℕ}
  {X Y I : Type} [Fintype X] [Fintype Y] {A B H : Op X}

def Z (β : ℝ) (A : Op X) := (NormedSpace.exp ((-(β:ℂ)) • A)).trace.re

theorem Z_eq (ha : A.IsHermitian) (β : ℝ) :
    Z β A = partition ha.eigenvalues β := by
  simp only [Z,← Complex.ofReal_neg,resolve_exp ha,trace_resolve_one,
    Complex.re_sum,Complex.ofReal_re,partition]

theorem Z_pos (ha : A.IsHermitian) (β : ℝ) : 0 < Z β A := by
  rw [Z_eq ha]; exact partition_pos ..

theorem peierls (ha : A.IsHermitian) (β : ℝ) {v : Wave X} (hu : mass v = 1) :
    Real.exp (-β*(ev v A).re) ≤ (ev v (NormedSpace.exp ((-(β:ℂ)) • A))).re := by
  rw [← Complex.ofReal_neg,resolve_exp ha,resolve_ev,cost_modes ha,mul_sum]
  have he := convexOn_exp.map_sum_le (t := univ)
    (w := fun i => ‖br (mode ha i) v‖^2) (p := fun i => -β * ha.eigenvalues i)
    (fun i _ => sq_nonneg _) ((mass_modes ha v).symm.trans hu) (fun _ _ => Set.mem_univ _)
  simpa only [smul_eq_mul,mul_left_comm (-β)] using he

theorem sum_energy (ha : A.IsHermitian) (B : Op X) :
    ∑ i, (ev (mode ha i) B).re = B.trace.re := by
  have he := trace_resolve ha (fun _ => 1) B
  rw [resolve_one,one_mul] at he
  simpa only [one_mul,Complex.re_sum] using congrArg Complex.re he.symm

theorem compare (ha : A.IsHermitian) (hb : B.IsHermitian) (hβ : 0 < β)
    (he : ∀ v, mass v = 1 → (ev v B).re ≤ (ev v A).re + r) :
    Real.log (Z β A) ≤ Real.log (Z β B) + β*r := by
  refine (Real.log_le_log (Z_pos ha β) (y := Z β B * Real.exp (β*r)) ?_).trans_eq ?_
  case refine_2 => rw [Real.log_mul (Z_pos hb β).ne' (Real.exp_pos _).ne',Real.log_exp]
  rw [Z_eq ha,partition,Z,← sum_energy ha,sum_mul]
  apply sum_le_sum
  intro i _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (peierls hb β (mode_unit ha i))
    (Real.exp_pos _).le)
  rw [← Real.exp_add,Real.exp_le_exp]
  have hh := he _ (mode_unit ha i)
  rw [mode_energy] at hh
  nlinarith

end Heat

end XY.Square
