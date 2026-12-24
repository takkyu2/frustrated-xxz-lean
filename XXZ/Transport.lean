module

public import XXZ.Wrap

/-!
# Nearest-neighbour exchange affinities in a single occupation basis
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Switch

open Diag Real

variable {X : Type} [Fintype X] {m : Table X} {p : Config X → ℝ}
  {t K μ : ℝ}

structure ProbLaw (p : Config X → ℝ) : Prop where
  nonneg : ∀ σ, 0 ≤ p σ
  mass : ∑ σ, p σ = 1

theorem prob_law (h : m ∈ ensembles X) : ProbLaw (Diag.prob m) :=
  ⟨Diag.nonneg (ensemble_family h),mass_one h⟩

def rootWave (p : Config X → ℝ) : Wave X := fun σ => √(p σ)
def root (p : Config X → ℝ) := pureMoments (rootWave p)

theorem root_mem (hp : ProbLaw p) : root p ∈ ensembles X := by
  apply pure_ensemble
  simp [mass,rootWave,abs_of_nonneg (sqrt_nonneg _),sq_sqrt (hp.nonneg _),hp.mass]

theorem prob_root (hp : ProbLaw p) : Diag.prob (root p) = p := by
  funext σ
  simp [root,prob_pure,rootWave,abs_of_nonneg (sqrt_nonneg _),sq_sqrt (hp.nonneg _)]

theorem entry_bound (h : Rep m) (σ τ : Config X) :
    ‖entry m σ τ‖ ≤ Real.sqrt (Diag.prob m σ) * Real.sqrt (Diag.prob m τ) := by
  obtain ⟨ψ,rfl⟩ := h
  rw [entry_family,prob_family,prob_family]
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul,Complex.norm_conj]
  exact Real.sum_mul_le_sqrt_mul_sqrt _ _ _

def affinityAt (p : Config X → ℝ) (σ τ : Config X) := √(p σ) * √(p τ)

def travel (p : Config X → ℝ) (T : Equiv.Perm (Config X)) (σ : Config X) :=
  affinityAt p σ (T σ)

omit [Fintype X] in
theorem travel_nonneg (p : Config X → ℝ) (T : Equiv.Perm (Config X)) (σ) :
    0 ≤ travel p T σ := mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _)

omit [Fintype X] in
theorem travel_symm (p : Config X → ℝ) {T : Equiv.Perm (Config X)} (h : Function.Involutive T) (σ) :
    travel p T (T σ) = travel p T σ := by simp [travel,affinityAt,h σ,mul_comm]

theorem affinityAt_le (hp : ProbLaw p) (σ τ) :
    affinityAt p σ τ ≤ (p σ + p τ)/2 := by
  unfold affinityAt
  nlinarith only [sq_nonneg (√(p σ)-√(p τ)),sq_sqrt (hp.nonneg σ),sq_sqrt (hp.nonneg τ)]

theorem travel_sum_le (hp : ProbLaw p) (T : Equiv.Perm (Config X)) : ∑ σ, travel p T σ ≤ 1 := by
  refine (Finset.sum_le_sum (s := Finset.univ) (fun σ _ => affinityAt_le hp σ (T σ))).trans ?_
  rw [← Finset.sum_div,Finset.sum_add_distrib,Equiv.sum_comp T,hp.mass]
  norm_num


theorem root_entry (p : Config X → ℝ) (σ τ : Config X) :
    entry (root p) σ τ = (affinityAt p σ τ : ℂ) := by
  simp [entry_pure,root,rootWave,affinityAt]

variable [DecidableEq X]

def swap (f : Bool ↪ X) := Diag.flip (f false) (f true)

omit [Fintype X] in
theorem swap_twice (f : Bool ↪ X) : Function.Involutive (swap f) := by
  intro σ
  funext i
  simp [swap,Diag.flip]

def dist (p : Config X → ℝ) (f : Bool ↪ X) := ∑ σ, travel p (swap f) σ

def align (m : Table X) (f : Bool ↪ X) := ∑ σ, (entry m σ (swap f σ)).re

theorem align_root (p : Config X → ℝ) (f : Bool ↪ X) : align (root p) f = dist p f := by
  simp [align,dist,root_entry,travel]

theorem align_le (hm : Rep m) (f : Bool ↪ X) : align m f ≤ dist (Diag.prob m) f :=
  Finset.sum_le_sum fun _ _ => (Complex.re_le_norm _).trans (entry_bound hm _ _)

theorem off_diag (hm : Rep m) (f : Bool ↪ X) :
    2 * pair m (f false) (f true) =
      align m f - Diag.mean m (fun σ => if σ (f false) = σ (f true) then 1 else 0) := by
  rw [edge_identity hm (f.injective.ne (by decide)),align,Diag.mean,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  by_cases he : σ (f false) = σ (f true)
  · have hi : swap f σ = σ := by
      funext i
      change σ (Equiv.swap _ _ i) = _
      by_cases h : i = f false
      · simp [h,he]
      by_cases k : i = f true
      · simp [k,he]
      rw [Equiv.swap_apply_of_ne_of_ne h k]
    rw [ite_eq_left he,ite_eq_left he,hi]
    simp [Diag.prob]
  · rw [ite_eq_right he,ite_eq_right he,mul_zero,sub_zero]
    rfl

def fee (t K μ : ℝ) (f : Bool ↪ X) (σ : Config X) :=
  t * (if σ (f false) = σ (f true) then 1 else 0) +
  K * (if σ (f false) ∧ σ (f true) then 1 else 0) -
  μ/2 * (if σ (f false) then 1 else 0)

def score (t K μ : ℝ) (p : Config X → ℝ) (f : Bool ↪ X) :=
  t * dist p f - ∑ σ, p σ * fee t K μ f σ

def amount (t K μ : ℝ) (m : Table X) (f : Bool ↪ X) :=
  2*t * pair m (f false) (f true) - K * joint m (f false) (f true) +
    μ/2 * pair m (f false) (f false)

theorem score_eq (hm : Rep m) (t K μ : ℝ) (f : Bool ↪ X) :
    score t K μ (Diag.prob m) f - amount t K μ m f =
      t * (dist (Diag.prob m) f - align m f) := by
  have h : Diag.mean m (fee t K μ f) =
      t * Diag.mean m (fun σ => if σ (f false) = σ (f true) then 1 else 0) +
      K * joint m (f false) (f true) - μ/2 * pair m (f false) (f false) := by
    unfold fee
    rw [mean_sub,mean_add,mean_mul,mean_mul,mean_mul,mean_joint hm,mean_num hm]
  unfold Diag.mean at h
  rw [score,h,amount]
  have hh := off_diag hm f
  unfold Diag.mean at hh
  linarith only [congrArg (t * ·) hh]

theorem score_root (hp : ProbLaw p) (t K μ : ℝ) (f : Bool ↪ X) :
    score t K μ p f = amount t K μ (root p) f := by
  have hh := score_eq (ensemble_family (root_mem hp)) t K μ f
  rw [prob_root hp,align_root,sub_self,mul_zero] at hh
  exact sub_eq_zero.mp hh

theorem amount_le (hm : Rep m) (ht : 0 < t) (K μ : ℝ) (f : Bool ↪ X) :
    amount t K μ m f ≤ score t K μ (Diag.prob m) f :=
  sub_nonneg.mp ((score_eq hm t K μ f).symm ▸ mul_nonneg ht.le (sub_nonneg.mpr (align_le hm f)) :
    0 ≤ score t K μ (Diag.prob m) f - amount t K μ m f)

variable {L : ℕ}

theorem amount_sum (t K μ : ℝ) (m : Table (Site L)) :
    (∑ x, ∑ a, amount t K μ m (edge L x a)) = -total t K μ L m := by
  simp only [total,XY.total,countPairs,Finset.mul_sum,← Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_bool,Fintype.sum_bool,Fintype.sum_bool]
  simp only [amount,edge,pairEmb,Function.Embedding.coeFn_mk,ite_true,Bool.false_eq_true,ite_false]
  ring

end Switch

end XY.Square
