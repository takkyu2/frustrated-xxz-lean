module

public import XXZ.LogGrowth
public import XXZ.Skew

/-!
# The complex Lee–Yang half-plane and its relation to the real source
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

def quarter (ψ : Wave X) := phased (fun _ => Complex.I) ψ

theorem quarter_norm (ψ : Wave X) : mass (quarter ψ) = mass ψ := by
  simp only [quarter,phased,mass,norm_mul,wavePhase_norm _ (fun _ => Complex.norm_I),one_mul]

theorem quarter_surjective (X : Type) [Fintype X] : Function.Surjective (quarter (X := X)) := by
  intro ψ
  let a := wavePhase (fun _ : X => Complex.I)
  refine ⟨fun σ => conj (a σ)*ψ σ,?_⟩
  funext σ
  change a σ * (conj (a σ) * ψ σ) = ψ σ
  rw [← mul_assoc,unit_mul_conj (wavePhase_norm _ (fun _ => Complex.norm_I) _),one_mul]

theorem quarter_ladder (ψ : Wave X) (x : X) (b : Bool) :
    ev (quarter ψ) (ladder x b) =
      (if b then -Complex.I else Complex.I) * ev ψ (ladder x b) := by
  have hh := congrFun (phase_moments (fun _ => Complex.I) (fun _ => Complex.norm_I) ψ) [(x,b)]
  simpa [pureMoments,rotate,quarter,wordPhase] using hh.symm

theorem quarter_X (ψ : Wave X) : ev (quarter ψ) (XY.transverse X) = ev ψ (∑ i, W i) := by
  simp only [XY.transverse,W,ev_sum,ev_add,ev_smul,ev_sub,ladder_adj,Bool.not_false,
    quarter_ladder,ite_true,Bool.false_eq_true,ite_false]
  exact sum_congr rfl fun _ _ => by ring

theorem W_h (i : X) : (W i).IsHermitian := by
  rw [IsHermitian,W,conjTranspose_smul,conjTranspose_sub,ladder_adj,ladder_adj]
  simp only [Complex.star_def,Complex.conj_I,Bool.not_true,Bool.not_false,neg_smul,← smul_neg,neg_sub]

theorem W_gen (i : X) {z : ℂ} (hz : 0 ≤ z.re) :
    Generates (changeBasis (z • W i)) := by
  rw [W,smul_smul,smul_sub,sub_eq_add_neg,← neg_smul,basis_add]
  exact (destroy_gen _ (by simpa)).add (create_gen _ (by simpa))

variable {t K μ h E : ℝ} {L : ℕ} {ψ : Wave (Site L)}

theorem quarter_energy (t K μ : ℝ) (L : ℕ) (ψ : Wave (Site L)) :
    energy t K μ L (quarter ψ) = energy t K μ L ψ := by
  rw [← total_pure,← total_pure,quarter,← phase_moments _ (fun _ => Complex.norm_I)]
  simp [total,XY.total,countPairs,joint,pair,rotate,wordPhase]

def stat (t K μ : ℝ) (L : ℕ) (z : ℂ) :=
  -hamiltonian t K μ L + z • ∑ i : Site L, W i

theorem stat_ev (t K μ x : ℝ) (L : ℕ) (ψ : Wave (Site L)) :
    (ev ψ (stat t K μ L x)).re = -(ev (quarter ψ) (fieldOp t K μ x L)).re := by
  have he : ev ψ (-hamiltonian t K μ L) = -ev ψ (hamiltonian t K μ L) := by
    rw [← neg_one_smul ℂ (hamiltonian t K μ L),ev_smul,neg_one_mul]
  rw [stat,ev_add,he,ev_smul,fieldOp,ev_sub,ev_smul,quarter_X]
  simp only [Complex.add_re,Complex.neg_re,Complex.sub_re]
  have hu := quarter_energy t K μ L ψ
  unfold energy at hu
  linarith

theorem stat_good (ht : 0 ≤ t) (hk : |K| ≤ 2*t) (μ : ℝ) (L : ℕ)
    (z : ℂ) (hz : z ∈ right) : Good (exp (stat t K μ L z)) := by
  refine ⟨?_,Matrix.isUnit_exp _⟩
  have hh := field_gen ht hk μ 0 (zero_le_one) L
  simp only [Complex.ofReal_one,neg_smul,one_smul,fieldOp,Complex.ofReal_zero,zero_smul,sub_zero] at hh
  rw [basis_exp,stat,basis_add,smul_sum,basis_sum]
  exact (hh.add (Generates.sum _ fun i _ => W_gen i (le_of_lt hz))).exp

end XY.Square.Ray
