module

public import XXZ.Batch

/-!
# Hellinger bounds and angular defects for a one-layer occupation law
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Switch

open Real

variable {X : Type} [Fintype X] {m : Table X} {p : Config X → ℝ} {ε δ : ℝ}

def expect (p k : Config X → ℝ) := ∑ σ, p σ * k σ

def TestFn (k : Config X → ℝ) := ∀ σ, k σ ∈ Set.Icc (0:ℝ) 2

theorem expect_nonneg {k : Config X → ℝ} (hp : ∀ σ, 0 ≤ p σ) (hk : TestFn k) : 0 ≤ expect p k :=
  Finset.sum_nonneg fun σ _ => mul_nonneg (hp σ) (hk σ).1

def cosine (m : Table X) (σ τ : Config X) :=
  (Diag.entry m σ τ).re / affinityAt (Diag.prob m) σ τ

def deviation (m : Table X) (σ τ : Config X) := 1 - cosine m σ τ

theorem cosine_bound (h : Rep m) (σ τ) : |cosine m σ τ| ≤ 1 := by
  have he : |(Diag.entry m σ τ).re| ≤ affinityAt (Diag.prob m) σ τ :=
    (Complex.abs_re_le_norm _).trans (entry_bound h _ _)
  rw [cosine,abs_div]
  exact div_le_one_of_le₀ (he.trans (le_abs_self _)) (abs_nonneg _)

theorem deviation_test (h : Rep m) (T : Equiv.Perm (Config X)) :
    TestFn (fun σ => deviation m σ (T σ)) := by
  intro σ
  have hb := abs_le.mp (cosine_bound h σ (T σ))
  exact ⟨sub_nonneg.mpr hb.2,by unfold deviation; linarith [hb.1]⟩

theorem deviation_product (h : Rep m) (σ τ) :
    affinityAt (Diag.prob m) σ τ * deviation m σ τ =
      affinityAt (Diag.prob m) σ τ - (Diag.entry m σ τ).re := by
  rw [deviation,cosine,mul_sub,mul_one]
  by_cases he : affinityAt (Diag.prob m) σ τ = 0
  · have hz := norm_le_zero_iff.mp ((entry_bound h σ τ).trans_eq he)
    simp [hz]
  rw [mul_div_cancel₀ _ he]

theorem cosine_formula {ι : Type} [Fintype ι] (ψ : ι → Wave X) (σ τ) :
    cosine (family ψ) σ τ = ∑ i, projDot (ψ i σ) (ψ i τ)
      (√(Diag.prob (family ψ) σ)) (√(Diag.prob (family ψ) τ)) := by
  rw [cosine,Diag.entry_family,Complex.re_sum,Finset.sum_div]
  simp only [projDot_eq,affinityAt]

theorem deviation_triangle (h : Rep m) (σ τ υ : Config X) :
    deviation m σ υ ≤ 2 * (deviation m σ τ + deviation m τ υ) := by
  have he : 4*cosine m σ τ + 4*cosine m τ υ - 2*cosine m σ υ ≤
      cosine m σ σ + 4*cosine m τ τ + cosine m υ υ := by
    obtain ⟨ψ,rfl⟩ := h
    simp only [cosine_formula,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun _ _ => projDot_bound _ _ _ _ _ _
  unfold deviation
  linarith only [he,(abs_le.mp (cosine_bound h σ σ)).2,
    (abs_le.mp (cosine_bound h τ τ)).2,(abs_le.mp (cosine_bound h υ υ)).2]

variable [DecidableEq X]

theorem deviation_weighted (h : Rep m) (f : Bool ↪ X) :
    expect (travel (Diag.prob m) (swap f)) (fun σ => deviation m σ (swap f σ)) =
    dist (Diag.prob m) f - align m f := by
  rw [dist,align,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => deviation_product h _ _

def profit (ε : ℝ) (p : Config X → ℝ) (f : Bool ↪ X) :=
  dist (blend ε p f) f - dist p f

theorem surplus (hp : ProbLaw p) (hε : ε ∈ Set.Icc (0:ℝ) 1) (f : Bool ↪ X) (σ) :
    (1-ε) * travel p (swap f) σ ≤ travel (blend ε p f) (swap f) σ := by
  refine le_trans (le_add_of_nonneg_right (mul_nonneg hε.1
    (travel_nonneg (p ∘ swap f) (swap f) σ))) ?_
  exact sqrt_mix (hp.nonneg _) (hp.nonneg _) (hp.nonneg _) (hp.nonneg _) hε

theorem cross_lower (hp : ProbLaw p) (hδ : δ ∈ Set.Icc (0:ℝ) (1/2))
    (f : Bool ↪ X) (σ) :
    δ / 2 * p σ ≤ travel (blend (δ^2) p f) (swap f) σ := by
  have h := hp.nonneg σ
  have hg := hp.nonneg (swap f σ)
  have he : δ^2 ∈ Set.Icc (0:ℝ) 1 := ⟨sq_nonneg _,by nlinarith [hδ.1,hδ.2]⟩
  have hq := hp.blend he f
  unfold travel affinityAt
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,sq_sqrt (hq.nonneg _),sq_sqrt (hq.nonneg _)]
  have h₁ : (1/4:ℝ)*p σ ≤ blend (δ^2) p f σ := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ h) (le_add_of_nonneg_right
      (mul_nonneg (sq_nonneg δ) hg))
    nlinarith [hδ.1,hδ.2]
  have h₂ : δ^2 * p σ ≤ blend (δ^2) p f (swap f σ) := by
    rw [blend,swap_twice f σ]
    exact le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr he.2) hg)
  convert mul_le_mul h₁ h₂ (by positivity) (hq.nonneg _) using 1
  ring

theorem compare_expect (hp : ProbLaw p) (hδ : δ ∈ Set.Icc (0:ℝ) (1/2))
    (f : Bool ↪ X) {k} (hk : TestFn k) :
    δ / 2 * expect p k ≤ expect (travel p (swap f)) k +
      2 * (profit (δ^2) p f + δ^2) := by
  have he : δ^2 ∈ Set.Icc (0:ℝ) 1 := ⟨sq_nonneg _,by nlinarith [hδ.1,hδ.2]⟩
  let w := travel p (swap f)
  let v := travel (blend (δ^2) p f) (swap f)
  have hs (σ) : δ / 2 * (p σ*k σ) ≤ w σ*k σ + 2*((v σ-w σ) + δ^2*w σ) := by
    have hb : (1-δ^2)* w σ ≤ v σ := surplus hp he f σ
    have hl : δ / 2 * p σ ≤ v σ := cross_lower hp hδ f σ
    have ht : 0 ≤ w σ := travel_nonneg _ _ _
    linarith only [mul_le_mul_of_nonneg_right hl (hk σ).1,
      mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr (hk σ).2),
      mul_nonneg (mul_nonneg (sq_nonneg δ) ht) (hk σ).1]
  have hh := Finset.sum_le_sum (s := Finset.univ) fun σ _ => hs σ
  simp only [← Finset.mul_sum,Finset.sum_add_distrib] at hh
  refine hh.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by norm_num)))
  · exact by unfold profit dist v w; rw [Finset.sum_sub_distrib]
  · exact mul_le_of_le_one_right (sq_nonneg _) (travel_sum_le hp _)

variable {r : State} {L : ℕ} {t K μ : ℝ}

theorem angle_bound (ht : 0 < t) (h : TI r) (K μ : ℝ) (y : Site L) (a : Bool) :
    dist (Diag.prob (sampleBox r L)) (edge L y a) - align (sampleBox r L) (edge L y a) ≤
      4 * excess t K μ r L / t := by
  apply (le_div_iff₀' ht).mpr
  rw [← score_eq (ensemble_family (sampleBox_mem h.1 _)) t K μ]
  have he := gain_bound h ht K μ (Set.left_mem_Icc.mpr zero_le_one) y a
  have hb (p : Config (Site L) → ℝ) (f : Bool ↪ Site L) : blend 0 p f = p := by
    funext σ
    simp [blend]
  simpa only [hb,mul_zero,add_zero] using he

theorem profit_bound (ht : 0 < t) (h : TI r) (K μ : ℝ) (hε : ε ∈ Set.Icc (0:ℝ) 1)
    (y : Site L) (a : Bool) :
    profit ε (Diag.prob (sampleBox r L)) (edge L y a) ≤
      (4 * excess t K μ r L + 26 * scale t K μ * ε) / t := by
  have hp := sampleBox_mem h.1 L
  have hf := blend_fee (prob_law hp) hε t K μ (edge L y a) (edge L y a)
  have hh := amount_le (ensemble_family hp) ht K μ (edge L y a)
  have he := gain_bound h ht K μ hε y a
  unfold score at he hh
  rw [le_div_iff₀' ht,profit]
  linarith only [he,hh,hf]

end Switch

end XY.Square
