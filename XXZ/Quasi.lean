module

public import XXZ.Angular

/-!
# Quasi-invariance along paths of finite particle exchanges
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Switch

open Real

abbrev PermSeq := ∀ L : ℕ, Equiv.Perm (Config (Site L))
abbrev LawSeq := ∀ L : ℕ, Config (Site L) → ℝ

def boxLaw (r : State) : LawSeq := fun L => Diag.prob (sampleBox r L)

def Vanish (p k : LawSeq) :=
  Tendsto (fun L => expect (p L) (k L)) atTop (𝓝 0)

def Walk (r : State) (T : PermSeq) : Prop :=
  (∀ k : LawSeq, (∀ L, TestFn (k L)) → Vanish (boxLaw r) k →
    Vanish (boxLaw r) (fun L => k L ∘ T L)) ∧
  Vanish (boxLaw r) (fun L σ => deviation (sampleBox r L) σ (T L σ))

def swaps (y : ∀ L, Site L) (a : Bool) : PermSeq :=
  fun L => swap (edge L (y L) a)

variable {X : Type} [Fintype X] {p k : Config X → ℝ} {r : State} {t K μ : ℝ}
  {P B : LawSeq} {T U : PermSeq}

theorem box_prob (h : Local r) (L) : ProbLaw (boxLaw r L) := prob_law (sampleBox_mem h L)

theorem expect_cs (hp : ProbLaw p) (hk : TestFn k) (Q : Equiv.Perm (Config X)) :
    expect (travel p Q) k ≤ √(expect p k) * √2 := by
  let f (σ) := p σ * k σ
  let g (σ) := p (Q σ) * k σ
  have hf (σ) : 0 ≤ f σ := mul_nonneg (hp.nonneg _) (hk _).1
  have hg (σ) : 0 ≤ g σ := mul_nonneg (hp.nonneg _) (hk _).1
  have hs : ∑ σ, g σ ≤ 2 := by
    refine (Finset.sum_le_sum (s := Finset.univ) fun σ _ =>
      mul_le_mul_of_nonneg_left (hk σ).2 (hp.nonneg (Q σ))).trans ?_
    rw [← Finset.sum_mul,Equiv.sum_comp Q,hp.mass,one_mul]
  refine le_trans ?_ ((sum_sqrt_mul_sqrt_le Finset.univ hf hg).trans
    (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hs) (sqrt_nonneg _)))
  refine le_of_eq (Finset.sum_congr rfl fun σ _ => ?_)
  unfold f g travel affinityAt
  rw [sqrt_mul (hp.nonneg _),sqrt_mul (hp.nonneg _),mul_mul_mul_comm,mul_self_sqrt (hk σ).1]

theorem Vanish.travel (hv : Vanish P B) (hp : ∀ L, ProbLaw (P L)) (hk : ∀ L, TestFn (B L))
    (T : PermSeq) : Vanish (fun L => Switch.travel (P L) (T L)) B := by
  refine squeeze_zero (fun L => expect_nonneg (travel_nonneg _ _) (hk L))
    (fun L => expect_cs (hp L) (hk L) (T L)) ?_
  simpa using (show Tendsto _ _ _ from (Tendsto.sqrt hv).mul_const (√2))

theorem compare_vanish (c : ℝ) (hc : 0 < c) {x y : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) (hy : Tendsto y atTop (𝓝 0))
    (h : ∀ i δ, δ ∈ Set.Icc (0:ℝ) (1/2) → δ / 2 * x i ≤ y i + c * δ^2) :
    Tendsto x atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  let δ := min (1/2) (ε/(4*c))
  have hd : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ : δ ∈ Set.Icc (0:ℝ) (1/2) := ⟨hd.le,min_le_left _ _⟩
  have hu : δ ≤ ε/(4*c) := min_le_right _ _
  have hk := (le_div_iff₀ (by positivity : 0 < 4*c)).mp hu
  filter_upwards [hy.eventually (gt_mem_nhds (show 0 < δ*ε/4 by positivity))] with i hi
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (hx i),← mul_lt_mul_iff_right₀ hd]
  linarith only [h i δ hδ,show y i < δ*ε/4 from hi,mul_le_mul_of_nonneg_left hk hd.le]

theorem transfer_vanish (ht : 0 < t) (h : Minimizes t K μ r) (y : ∀ L, Site L) (a : Bool)
    (hk : ∀ L, TestFn (B L))
    (hv : Vanish (fun L => travel (boxLaw r L) (swaps y a L)) B) : Vanish (boxLaw r) B := by
  let v (L : ℕ) := expect (travel (boxLaw r L) (swaps y a L)) (B L)
  have he : Tendsto (fun L => v L + 8 * excess t K μ r L / t) atTop (𝓝 0) := by
    simpa using (show Tendsto v atTop (𝓝 0) from hv).add (((excess_zero h).const_mul 8).div_const t)
  have hs := scale_nonneg t K μ
  refine compare_vanish (52 * scale t K μ / t + 2) (by positivity)
    (fun L => expect_nonneg (box_prob h.1.1 L).nonneg (hk L)) he ?_
  intro L δ hδ
  have hd : δ^2 ∈ Set.Icc (0:ℝ) 1 := ⟨sq_nonneg _,by nlinarith [hδ.1,hδ.2]⟩
  have hb := compare_expect (box_prob h.1.1 L) hδ (edge L (y L) a) (hk L)
  have hp := profit_bound ht h.1 K μ hd (y L) a
  unfold v boxLaw swaps
  unfold boxLaw at hb
  simp only [div_eq_mul_inv] at hp ⊢
  linarith only [hb,hp]

theorem travel_pull (p k : Config X → ℝ) (Q : Equiv.Perm (Config X)) (hq : Function.Involutive Q) :
    expect (travel p Q) k = expect (travel p Q) (k ∘ Q) := by
  unfold expect
  symm
  refine Fintype.sum_equiv Q _ _ fun σ => ?_
  rw [travel_symm _ hq]
  rfl

theorem walk_swaps (ht : 0 < t) (h : Minimizes t K μ r) (y : ∀ L, Site L) (a : Bool) :
    Walk r (swaps y a) := by
  have hm (L) : Rep (sampleBox r L) := ensemble_family (sampleBox_mem h.1.1 L)
  constructor
  · intro k hk hv
    apply transfer_vanish (B := fun L => k L ∘ swaps y a L) ht h y a (fun L σ => hk L _)
    have he := hv.travel (box_prob h.1.1) hk (swaps y a)
    unfold Vanish at he ⊢
    apply he.congr' (Eventually.of_forall ?_)
    intro L
    exact travel_pull _ _ _ (swap_twice _)
  · have hd (L) := deviation_test (hm L) (swaps y a L)
    apply transfer_vanish ht h y a hd
    refine squeeze_zero (fun L => expect_nonneg (travel_nonneg _ _) (hd L))
      (g := fun L => 4 * excess t K μ r L / t) ?_ ?_
    · intro L
      unfold swaps boxLaw
      rw [deviation_weighted (hm L)]
      exact angle_bound ht h.1 K μ _ _
    · simpa using ((excess_zero h).const_mul 4).div_const t

theorem walk_id (h : Local r) : Walk r (fun _ => Equiv.refl _) := by
  refine ⟨fun _ _ hv => hv,?_⟩
  have he (L) : expect (boxLaw r L) (fun σ => deviation (sampleBox r L) σ σ) = 0 := by
    apply Finset.sum_eq_zero
    intro σ _
    have hm : Rep (sampleBox r L) := ensemble_family (sampleBox_mem h L)
    have hh := deviation_product hm σ σ
    rw [affinityAt,mul_self_sqrt (Diag.nonneg hm σ)] at hh
    exact hh.trans (sub_self _)
  exact (tendsto_const_nhds (x := (0:ℝ))).congr' (Eventually.of_forall fun L => (he L).symm)

theorem Walk.trans (h : Local r) (ht : Walk r T) (hu : Walk r U) :
    Walk r (fun L => (T L).trans (U L)) := by
  refine ⟨fun k hk hv => ht.1 (fun L => k L ∘ U L) (fun L σ => hk L (U L σ)) (hu.1 k hk hv),?_⟩
  have hm (L) : Rep (sampleBox r L) := ensemble_family (sampleBox_mem h L)
  have hv := ht.1 (fun L σ => deviation (sampleBox r L) σ (U L σ)) (fun L => deviation_test (hm L) (U L)) hu.2
  have ht' := ht.2
  unfold Vanish at ht' hv ⊢
  have hz := Tendsto.const_mul (2:ℝ) (Tendsto.add ht' hv)
  rw [add_zero,mul_zero] at hz
  refine squeeze_zero (fun L => expect_nonneg (box_prob h L).nonneg (deviation_test (hm L) ((T L).trans (U L)))) ?_ hz
  intro L
  unfold expect
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ => ?_
  rw [← mul_add,mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (deviation_triangle (hm L) _ _ _) ((box_prob h L).nonneg σ)


end Switch

end XY.Square
