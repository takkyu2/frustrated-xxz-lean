module

public import XXZ.FacetLocal

/-!
# Entrywise comparison of the one-record step with the exact exponential
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Facet

open Finset Matrix NormedSpace Mirror Crown
open scoped Matrix.Norms.Operator

variable {t K h β a c C ρ : ℝ} {L R : ℕ}

variable {N : ℕ} [NeZero N]

open scoped ComplexOrder

theorem linear_le {X : Type} [Fintype X] (A : Op X)
    (ha : ∀ i j, 0 ≤ A i j) (n : ℕ) (i j : Config X) :
    (1 + n • A : Op X) i j ≤ ((1+A)^n) i j := by
  induction n generalizing i j with
  | zero => simp
  | succ n ih =>
    have hd (k l : Config X) : 0 ≤ ((1:Op X) + A) k l := by
      rw [Matrix.add_apply,Matrix.one_apply]
      exact add_nonneg (by split <;> simp) (ha _ _)
    have h : ((1 + n • A : Op X) * (1+A)) i j ≤ (((1+A)^n) * (1+A)) i j := by
      rw [Matrix.mul_apply,Matrix.mul_apply]
      exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (ih i k) (hd k j)
    rw [pow_succ]
    refine le_trans ?_ h
    rw [add_mul,one_mul,mul_add,mul_one,← add_assoc,add_assoc (1:Op X) A,
      succ_nsmul,add_comm (n • A) A,Matrix.add_apply _ ((n • A) * A)]
    have hp : 0 ≤ ((n • A) * A) i j := by
      rw [Matrix.mul_apply]
      exact sum_nonneg fun k _ => mul_nonneg (by rw [Matrix.smul_apply]; exact nsmul_nonneg (ha i k) n) (ha _ _)
    exact le_add_of_nonneg_right hp

theorem ofReal_nn {a : ℝ} (h : 0 ≤ a) : 0 ≤ (a:ℂ) := Complex.nonneg_iff.mpr ⟨h,rfl⟩

theorem evol_nn (ht : 0 < t) (hk : 2*t < K) (σ τ : Config (Site L)) :
    0 ≤ evolution t K L σ τ := by
  rw [evolution,Matrix.sum_apply]
  refine sum_nonneg fun m _ => ?_
  rw [Matrix.smul_apply,smul_eq_mul]
  have hm : 0 ≤ stamp m σ τ := by
    rw [show stamp m = localOp (some m) from rfl,local_eq]
    split <;> simp
  exact mul_nonneg (ofReal_nn (rate_pos ht hk m).le) hm

theorem mesh_le (ht : 0 < t) (hk : 2*t < K) (hp : 0 ≤ β)
    (σ τ : Config (Site L)) : mesh t K β L σ τ ≤ raw t K β L σ τ := by
  have he := (show Continuous (fun B : Op (Site L) => B σ τ) from
    continuous_apply_apply _ _).continuousAt.tendsto.comp (mesh_limit t K β L)
  refine ge_of_tendsto he ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  let A := Disk.dt n • ((β:ℂ) • evolution t K L)
  have hA (i j : Config (Site L)) : 0 ≤ A i j := by
    simp only [A,Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
    exact mul_nonneg (ofReal_nn (by unfold Disk.dt; positivity))
      (mul_nonneg (ofReal_nn hp) (evol_nn ht hk i j))
  have ha : (n • A : Op (Site L)) = (β:ℂ) • evolution t K L := by
    rw [← Nat.cast_smul_eq_nsmul ℝ]
    simp [A,smul_smul,Disk.dt,hn.ne']
  simp only [Function.comp_apply,mesh_eq]
  have hh := linear_le A hA n σ τ
  rw [ha,← one_smul ℝ ((β:ℂ) • evolution t K L),← mesh_eq,one_mul] at hh
  exact hh

end XY.Square.Facet
