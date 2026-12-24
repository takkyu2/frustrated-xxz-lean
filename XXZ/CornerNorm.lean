module

public import XXZ.Branch
public import XXZ.TracePath

/-!
# One nonzero matrix element controls the Euclidean norm of a stable period
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Ray

open Metric

open Disk Upper NormedSpace
open scoped Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] [DecidableEq X] {A B : Op X}

omit [DecidableEq X] in
theorem change_ne (h : A ≠ 0) : changeBasis A ≠ 0 := by
  intro e
  let F := tensor (fun _ : X => unr)
  let G := tensor (fun _ : X => rot)
  have hu : G * F = 1 := by simp [G,F,tensor_mul,rot_right]
  have hh := congrArg (fun T => G * T * F) (show F * A * G = 0 from e)
  simp only [← mul_assoc,hu,one_mul,mul_zero,zero_mul] at hh
  exact h (by simpa [mul_assoc,hu] using hh)

def read (X : Type) [Fintype X] : Op X →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap (⟨⟨fun T => corner (changeBasis T),
    fun _ _ => by simp [basis_add,corner]⟩,fun c T => by simp [basis_smul,corner]⟩ :
    Op X →ₗ[ℂ] ℂ)

omit [DecidableEq X] in
theorem read_ne (ha : Good A) : read X A ≠ 0 := ha.nz.corner_ne

theorem norm_control (X : Type) [Fintype X] [DecidableEq X] :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : Op X, Good T →
      |Real.log ‖read X T‖ - Real.log ‖T‖| ≤ C := by
  let s := sphere (0:Op X) 1 ∩ {T : Op X | Stable (changeBasis T)}
  have hc : IsCompact s := (isCompact_sphere _ _).inter_right
    (stable_closed.preimage (show Continuous (changeBasis (X := X)) by
      unfold changeBasis; fun_prop))
  have hn : s.Nonempty := ⟨1,by simp,by simpa using (stable_one (X := X))⟩
  have he (T) (ht : T ∈ s) : read X T ≠ 0 :=
    (ht.2.nz (change_ne (fun e => by have hh := ht.1; simp [e] at hh))).corner_ne
  have hv : ContinuousOn (fun T => |Real.log ‖read X T‖|) s :=
    (((read X).continuous.norm.continuousOn.log
      (fun T ht => norm_ne_zero_iff.mpr (he T ht)))).abs
  obtain ⟨B,_,hB⟩ := hc.exists_isMaxOn hn hv
  refine ⟨|Real.log ‖read X B‖|,abs_nonneg _,?_⟩
  intro T hT
  let c := (‖T‖:ℂ)⁻¹
  have ht := hT.unit.ne_zero
  have hct : c ≠ 0 := by simp [c,ht]
  have hs : c • T ∈ s := by
    refine ⟨by simp [norm_smul,c,ht],?_⟩
    change Stable (changeBasis _)
    rw [basis_smul]
    exact hT.stable.smul hct
  have hu := hB hs
  change |Real.log ‖read X (c • T)‖| ≤ _ at hu
  rw [map_smul,norm_smul,Real.log_mul (norm_ne_zero_iff.mpr hct)
    (norm_ne_zero_iff.mpr (read_ne hT))] at hu
  simpa [c,sub_eq_neg_add,Real.log_inv] using hu

omit [DecidableEq X] in
theorem good_pow (h : Good A) (n : ℕ) : Good (A^n) := by
  induction n with
  | zero => simpa using (good_one (X := X))
  | succ n ih => rw [pow_succ]; exact ih.mul h

omit [DecidableEq X] in
theorem norm_dyadic (h : A.IsHermitian) (n : ℕ) : ‖A^(2^n:ℕ)‖ = ‖A‖^(2^n:ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_mul,pow_mul,sq,sq,← ih]
    exact ((congrArg (fun B => ‖B * A^(2^n:ℕ)‖) (h.isSelfAdjoint.pow (2^n)).symm).trans
      CStarRing.norm_star_mul_self)

end XY.Square.Ray
