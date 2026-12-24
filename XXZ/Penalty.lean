module

public import XXZ.PositiveView

/-!
# Finite-volume convex fitting of the diagonal law
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Selection

open Switch XY.Square.Dynamic Matrix Finset
open scoped Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {L : ℕ} {m n : Table (Site L)} {ω η : State}
  {t K μ h E δ : ℝ} {S : Finset (Word Cell)} {ψ : Wave (Site L)}

def bare (t K μ h : ℝ) (η : State) := densityEnergy t K μ η - 2*h*(amplitude η).re

def penalty (S : Finset (Word Cell)) (ω η : State) :=
  ∑ w ∈ S, ((η (cyl w)).re - (ω (cyl w)).re)^2

def fit (t K μ h δ : ℝ) (S : Finset (Word Cell)) (ω η : State) :=
  bare t K μ h η + δ * penalty S ω η

def FitsBox (t K μ h δ : ℝ) (S : Finset (Word Cell)) (ω : State) (m : Table (Site L)) :=
  m ∈ ensembles (Site L) ∧ ∀ n ∈ ensembles (Site L),
    fit t K μ h δ S ω (image m) ≤ fit t K μ h δ S ω (image n)

theorem bare_cont (t K μ h : ℝ) : Continuous (bare t K μ h) :=
  (continuous_densityEnergy _ _ _).sub (continuous_const.mul (by unfold amplitude; fun_prop))

theorem penalty_cont (S : Finset (Word Cell)) (ω : State) : Continuous (penalty S ω) := by
  unfold penalty
  fun_prop

theorem fit_cont (t K μ h δ : ℝ) (S : Finset (Word Cell)) (ω : State) :
    Continuous (fit t K μ h δ S ω) :=
  (bare_cont _ _ _ _).add (continuous_const.mul (penalty_cont _ _))

theorem bare_mix (t K μ h : ℝ) (ω η : State) (a b : ℝ) :
    bare t K μ h (a • ω + b • η) = a * bare t K μ h ω + b * bare t K μ h η := by
  simp only [bare,densityEnergy,rho,corr,pairs,joint,amplitude,Pi.add_apply,Pi.smul_apply,
    Complex.add_re,Complex.smul_re,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum]
  ring

theorem bare_pure (t K μ h : ℝ) (ψ : Wave (Site L)) :
    bare t K μ h (image (pureMoments ψ)) = (ev ψ (fieldOp t K μ h L)).re / volume L := by
  have ha : (amplitude (averaged L ψ)).re = bias L (pureMoments ψ) / volume L := by
    rw [amplitude,averaged_eq,← Complex.ofReal_inv,Complex.re_ofReal_mul,Complex.re_sum]
    simp [bias,shiftMap,div_eq_inv_mul]
  rw [image_pure,bare,averaged_energy,ha,fieldOp,ev_sub,ev_smul,Complex.sub_re,
    Complex.re_ofReal_mul,← bias_pure,energy]
  ring

theorem view_total (hu : Uniform m) (t K μ : ℝ) :
    total t K μ L m = volume L * densityEnergy t K μ (view m) := by
  have he (x) : pair m x x = pair m 0 0 := by simpa using hu.pair x 0
  simp only [total,XY.total,countPairs,hu.pair,hu.joint,he,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]
  simp only [densityEnergy,pairs,rho,corr,view,pair,joint,volume,
    relabel_cons,relabel_nil,project_zero]
  ring

theorem root_fit (ht : 0 < t) (hh : 0 ≤ h) (hm : m ∈ ensembles (Site L)) (hu : Uniform m) :
    fit t K μ h δ S ω (image (root (Diag.prob m))) ≤ fit t K μ h δ S ω (image m) := by
  have hp := Switch.prob_law hm
  have hr := root_mem hp
  have hs : Uniform (root (Diag.prob m)) := uniform_table (root_uniform hu (ensemble_family hm))
  have hf : penalty S ω (view (root (Diag.prob m))) = penalty S ω (view m) := by
    simp only [penalty,view,cyl_relabel,cyl_eval (ensemble_family hr),cyl_eval (ensemble_family hm),
      prob_root hp]
  rw [image_eq hu,image_eq hs,fit,fit,hf,bare,bare]
  refine add_le_add_left (sub_le_sub ?_ (mul_le_mul_of_nonneg_left
    (read_root hm (relabel (project L) [(0,false)])) (by positivity))) _
  apply le_of_mul_le_mul_left _ (volume_pos L)
  rw [← view_total hs,← view_total hu,← neg_le_neg_iff,← amount_sum,← amount_sum]
  exact sum_le_sum fun x _ => sum_le_sum fun a _ =>
    (amount_le (ensemble_family hm) ht _ _ _).trans_eq (score_root hp _ _ _ _)

theorem choose_box (ht : 0 < t) (K μ : ℝ) (hh : 0 ≤ h) (δ : ℝ)
    (S : Finset (Word Cell)) (ω : State) (L : ℕ) :
    ∃ ψ : Wave (Site L), mass ψ = 1 ∧ Upper.Plain ψ ∧ (∀ σ, 0 ≤ (ψ σ).re) ∧ UniformWave ψ ∧
      FitsBox t K μ h δ S ω (pureMoments ψ) := by
  obtain ⟨ψ,hψ⟩ := unit_nonempty (Site L)
  obtain ⟨m,hm,hmin⟩ := (compact (Site L)).exists_isMinOn ⟨_,pure_ensemble hψ⟩
    (((fit_cont t K μ h δ S ω).comp (image_cont L)).continuousOn)
  have hv := central_mem hm
  have hu := central_uniform m
  refine ⟨_,root_mass hv,?_,?_,root_uniform hu (ensemble_family hv),root_mem (Switch.prob_law hv),?_⟩
  · intro i
    simp [Switch.rootWave]
  · exact fun _ => Real.sqrt_nonneg _
  intro n hn
  have hx : image (central m) = image m := image_eq hu
  exact (root_fit ht hh hv hu).trans (by rw [hx]; exact hmin hn)

end XY.Square.Selection
