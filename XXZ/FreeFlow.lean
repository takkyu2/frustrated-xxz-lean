module

public import XXZ.RealPath

/-!
# Real positive contractions and their action on a source ground vector
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Upper

open Matrix NormedSpace
open scoped Matrix.Norms.Operator

variable {X : Type} [Fintype X] {ψ : Wave X} {A B T : Op X} {a b : ℝ}

def Small (A : Op X) (r : ℝ) : Prop := ∀ v, mass (A *ᵥ v) ≤ r^2 * mass v

theorem Small.mul (ha : Small A a) (hb : Small B b) : Small (A*B) (a*b) := by
  intro v
  rw [← mulVec_mulVec,mul_pow,mul_assoc]
  exact (ha _).trans (mul_le_mul_of_nonneg_left (hb _) (sq_nonneg _))

theorem Small.scale (ha : Small A a) (c : ℂ) : Small (c • A) (‖c‖*a) := by
  intro v
  rw [Matrix.smul_mulVec,mass_smul,mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (ha v) (sq_nonneg _)

theorem Small.weaken (ha : Small A a) (hp : 0 ≤ a) (hb : a ≤ b) : Small A b :=
  fun v => (ha v).trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hb 2) (mass_nonneg _))

theorem Small.one : Small (1 : Op X) 1 := by intro v; simp

theorem Small.ev_le (ha : Small A a) (hu : mass ψ = 1) : ‖ev ψ A‖ ≤ |a| := by
  have he : ‖ev ψ A‖ ≤ Real.sqrt (mass ψ) * Real.sqrt (mass (A *ᵥ ψ)) := by
    refine (norm_sum_le ..).trans ?_
    simp only [norm_mul,Complex.norm_conj]
    exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _
  refine he.trans ?_
  have hv := Real.sqrt_le_sqrt (ha ψ)
  rw [hu,mul_one,Real.sqrt_sq_eq_abs] at hv
  rwa [hu,Real.sqrt_one,one_mul]

theorem Small.add (ha : Small A a) (hb : Small B b) : Small (A+B) (2*(|a|+|b|)) := by
  intro v
  have he : mass ((A+B) *ᵥ v) ≤ 2*mass (A *ᵥ v) + 2*mass (B *ᵥ v) := by
    simp only [Matrix.add_mulVec,mass,Pi.add_apply,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun σ _ => by
      refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ..) 2).trans ?_
      nlinarith [sq_nonneg (‖(A *ᵥ v) σ‖ - ‖(B *ᵥ v) σ‖)]
  have hh : 2*a^2 + 2*b^2 ≤ (2*(|a|+|b|))^2 := by
    rw [mul_pow,add_sq,sq_abs,sq_abs]
    nlinarith only [sq_nonneg a,sq_nonneg b,mul_nonneg (abs_nonneg a) (abs_nonneg b)]
  linarith only [he,ha v,hb v,mul_le_mul_of_nonneg_right hh (mass_nonneg v)]

structure Flow (ψ : Wave X) (T : Op X) : Prop where
  good : Good T
  real : Fixed T
  symm : T.IsHermitian
  fixes : T *ᵥ ψ = ψ
  small : Small T 1

theorem Flow.one (ψ : Wave X) : Flow ψ 1 :=
  ⟨good_one,fixed_one,Matrix.isHermitian_one,Matrix.one_mulVec _,Small.one⟩

theorem Flow.pow (h : Flow ψ T) (n : ℕ) : Flow ψ (T^n) := by
  induction n with
  | zero => rw [pow_zero]; exact one _
  | succ n ih =>
    refine ⟨?_,?_,h.symm.pow _,?_,?_⟩
    · rw [pow_succ]
      exact ih.good.mul h.good
    · rw [pow_succ]
      exact ih.real.mul h.real
    · rw [pow_succ,← mulVec_mulVec,h.fixes,ih.fixes]
    · rw [pow_succ]
      simpa using ih.small.mul h.small

theorem Flow.right (h : Flow ψ T) (A : Op X) : ev ψ (A*T) = ev ψ A := by
  rw [← br_ev,← mulVec_mulVec,h.fixes,br_ev]

theorem Flow.left (h : Flow ψ T) (A : Op X) : ev ψ (T*A) = ev ψ A := by
  have he := br_mul ψ T A
  rw [h.fixes,h.symm.eq,br_ev] at he
  exact he.symm

theorem kernel_mul (ha : A.IsHermitian) (s u : ℝ) : kernel A s * kernel A u = kernel A (s+u) := by
  simp only [kernel,← Complex.ofReal_neg,resolve_exp ha,resolve_mul]
  congr 1
  funext i
  rw [← Complex.ofReal_mul,← Real.exp_add,neg_add,add_mul]

theorem kernel_pow (ha : A.IsHermitian) (s : ℝ) (n : ℕ) :
    kernel A s ^ n = kernel A (n*s) := by
  induction n with
  | zero => simp [kernel]
  | succ n ih => rw [pow_succ,ih,kernel_mul ha,Nat.cast_succ,add_mul,one_mul]

theorem kernel_zero (A : Op X) : kernel A 0 = 1 := by simp [kernel]

theorem kernel_symm (ha : A.IsHermitian) (s : ℝ) : (kernel A s).IsHermitian := by
  rw [kernel,← Complex.ofReal_neg,resolve_exp ha]
  exact resolve_real ha _

theorem kernel_ev (ha : A.IsHermitian) (s : ℝ) (v : Wave X) :
    (ev v (kernel A s)).re =
      ∑ i, ‖br (mode ha i) v‖^2 * Real.exp (-s * ha.eigenvalues i) := by
  rw [kernel,← Complex.ofReal_neg,resolve_exp ha,resolve_ev]

theorem kernel_small (ha : A.IsHermitian) (hn : ∀ i, 0 ≤ ha.eigenvalues i)
    (hs : 0 ≤ a) : Small (kernel A a) 1 := by
  intro v
  have he := congrArg Complex.re (ev_square v (kernel A a))
  rw [(kernel_symm ha a).eq,kernel_mul ha,kernel_ev ha,Complex.ofReal_re] at he
  rw [← he,one_pow,one_mul,mass_modes ha v]
  exact Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (sq_nonneg _)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (by linarith) (hn _)))

theorem kernel_fixes (hz : A *ᵥ ψ = 0) (a : ℝ) : kernel A a *ᵥ ψ = ψ := by
  let B := (-(a:ℂ)) • A
  have he : B *ᵥ ψ = 0 := by rw [show B = _ from rfl,Matrix.smul_mulVec,hz,smul_zero]
  have hv (n : ℕ) : B^(n+1) *ᵥ ψ = 0 := by rw [pow_succ,← mulVec_mulVec,he,mulVec_zero]
  have hc : Continuous (fun M : Op X => M *ᵥ ψ) := by unfold Matrix.mulVec dotProduct; fun_prop
  have hu := (expSeries_hasSum_exp (𝕂 := ℂ) B)
  have ht := (hc.tendsto _).comp hu
  change exp B *ᵥ ψ = _
  symm
  apply tendsto_nhds_unique _ ht
  apply Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [eventually_ge_atTop ({0} : Finset ℕ)] with s hs
  simp only [Function.comp_apply,Matrix.sum_mulVec]
  rw [Finset.sum_eq_single_of_mem 0 (hs (Finset.mem_singleton_self _))]
  · simp [expSeries_apply_eq]
  · intro i _ hi
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
    simp [expSeries_apply_eq,hv,Matrix.smul_mulVec]

variable {t K μ h E : ℝ} {L : ℕ} {φ : Wave (Site L)}

theorem source_flow (ht : 0 ≤ t) (hk : |K| ≤ 2*t)
    (hg : FieldGround t K μ h E L φ) (ha : 0 ≤ a) :
    Flow φ (kernel (gapOp t K μ h E L) a) :=
  ⟨good_kernel ht hk μ h E L ha,(fixed_gap ..).kernel _,kernel_symm (gap_hermitian ..) _,
    kernel_fixes hg.zero _,kernel_small (gap_hermitian ..) hg.nonneg ha⟩

end XY.Square.Upper
