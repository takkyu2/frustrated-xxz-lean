module

public import XXZ.Period

/-!
# Sharp logarithmic norm at a self-adjoint generator and one-sided growth bounds
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ray

open Metric

open Disk Upper NormedSpace
open scoped Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {A B : Op X}

open Matrix Finset

theorem norm_resolve (ha : A.IsHermitian) (f : Config X → ℂ) :
    ‖resolve ha f‖ = ‖f‖ := by
  let U : unitary (Op X) := ha.eigenvectorUnitary
  change ‖(U : Op X) * diagonal f * (↑(star U) : Op X)‖ = _
  rw [CStarRing.norm_mul_coe_unitary,CStarRing.norm_coe_unitary_mul,l2_opNorm_diagonal]

theorem exp_norm (ha : A.IsHermitian) {C : ℝ}
    (h : ∀ v, mass v = 1 → (ev v A).re ≤ C) {β : ℝ} (hb : 0 ≤ β) :
    ‖exp ((β:ℂ) • A)‖ ≤ Real.exp (β*C) := by
  rw [resolve_exp ha,norm_resolve,pi_norm_le_iff_of_nonneg (Real.exp_pos _).le]
  intro i
  simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  apply mul_le_mul_of_nonneg_left _ hb
  exact (mode_energy ha i).symm.le.trans (h _ (mode_unit ha i))

theorem select_value (ha : A.IsHermitian) : ∃ i,
    ∀ v, mass v = 1 → (ev v A).re ≤ ha.eigenvalues i := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ ha.eigenvalues univ_nonempty
  refine ⟨i,?_⟩
  intro v hv
  have he := resolve_ev ha (fun _ => 1) v
  simp only [Complex.ofReal_one,resolve_one,ev_one,Complex.one_re,mul_one,hv] at he
  have hu := resolve_ev ha ha.eigenvalues v
  rw [resolve_eq] at hu
  rw [hu]
  calc
    _ ≤ ∑ j, ‖br (mode ha j) v‖^2 * ha.eigenvalues i :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (hi j hj) (sq_nonneg _)
    _ = _ := by rw [← sum_mul,← he,one_mul]

theorem exp_log_norm (ha : A.IsHermitian) {C : ℝ}
    (h : ∀ v, mass v = 1 → (ev v A).re ≤ C)
    (k : ∃ v, mass v = 1 ∧ (ev v A).re = C) :
    Real.log ‖exp A‖ = C := by
  obtain ⟨v,hv,hc⟩ := k
  obtain ⟨i,hi⟩ := select_value ha
  have hb := exp_norm ha h zero_le_one
  rw [Complex.ofReal_one,one_smul,one_mul] at hb
  have hl : Real.exp C ≤ ‖exp A‖ := by
    rw [← one_smul ℂ A,← Complex.ofReal_one, resolve_exp ha,norm_resolve]
    apply le_trans _ (norm_le_pi_norm _ i)
    simp only [one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
      Real.exp_le_exp]
    exact hc.ge.trans (hi _ hv)
  rw [le_antisymm hb hl,Real.log_exp]

end XY.Square.Ray
