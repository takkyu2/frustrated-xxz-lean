module

public import XXZ.Transport

/-!
# Interaction cost of disjoint stochastic swaps
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square

namespace Switch

open Real

variable {X : Type} [Fintype X] [DecidableEq X] {p q : Config X → ℝ}
  {t K μ ε : ℝ} {f g : Bool ↪ X}

def blend (ε : ℝ) (p : Config X → ℝ) (f : Bool ↪ X) : Config X → ℝ :=
  fun σ => (1-ε) * p σ + ε * p (swap f σ)

theorem ProbLaw.blend (hp : ProbLaw p) (hε : ε ∈ Set.Icc (0:ℝ) 1) (f : Bool ↪ X) :
    ProbLaw (Switch.blend ε p f) := by
  constructor
  · intro σ
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hε.2) (hp.nonneg _)) (mul_nonneg hε.1 (hp.nonneg _))
  · simp only [Switch.blend,Finset.sum_add_distrib,← Finset.mul_sum,Equiv.sum_comp (swap f),
      hp.mass]
    ring

omit [Fintype X] in
theorem conjugate (e : Equiv.Perm X) (f : Bool ↪ X) (σ : Config X) :
    swap f (σ ∘ e) = swap (f.trans e.toEmbedding) σ ∘ e := by
  funext i
  change σ (e (Equiv.swap _ _ i)) = σ (Equiv.swap (e _) (e _) (e i))
  rw [Equiv.swap_apply_apply]
  simp

omit [Fintype X] in
theorem swap_comm (h : Apart f g) (σ) : swap f (swap g σ) = swap g (swap f σ) := by
  have he : f.trans (Equiv.swap (g false) (g true)).toEmbedding = f := by
    ext i
    exact Equiv.swap_apply_of_ne_of_ne (h _ _) (h _ _)
  have hr := conjugate (Equiv.swap (g false) (g true)) f σ
  rw [he] at hr
  exact hr

omit [Fintype X] in
theorem blend_comm (h : Apart f g) (ε : ℝ) (p : Config X → ℝ) :
    blend ε (blend ε p f) g = blend ε (blend ε p g) f := by
  funext σ
  simp only [blend,swap_comm h]
  ring

def scale (t K μ : ℝ) := |t|+|K|+|μ|

theorem scale_nonneg (t K μ : ℝ) : 0 ≤ scale t K μ := by unfold scale; positivity

omit [Fintype X] [DecidableEq X] in
theorem fee_range (t K μ : ℝ) (f : Bool ↪ X) (σ : Config X) :
    |fee t K μ f σ| ≤ scale t K μ := by
  unfold fee scale
  refine (abs_sub _ _).trans (add_le_add ((abs_add_le ..).trans (add_le_add ?_ ?_)) ?_)
  · split <;> simp
  · split <;> simp
  · split
    · rw [mul_one,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith [abs_nonneg μ]
    · simp

omit [DecidableEq X] in
theorem cost_range (hp : ProbLaw p) (t K μ : ℝ) (f : Bool ↪ X) :
    |∑ σ, p σ * fee t K μ f σ| ≤ scale t K μ := by
  refine (Finset.abs_sum_le_sum_abs ..).trans ?_
  have he (σ) : |p σ * fee t K μ f σ| ≤ p σ * scale t K μ := by
    rw [abs_mul,abs_of_nonneg (hp.nonneg σ)]
    exact mul_le_mul_of_nonneg_left (fee_range ..) (hp.nonneg _)
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => he i).trans_eq ?_
  rw [← Finset.sum_mul,hp.mass,one_mul]

theorem blend_fee (hp : ProbLaw p) (hε : ε ∈ Set.Icc (0:ℝ) 1)
    (t K μ : ℝ) (f g : Bool ↪ X) :
    (∑ σ, blend ε p f σ * fee t K μ g σ) - (∑ σ, p σ * fee t K μ g σ) ≤
      2 * scale t K μ * ε := by
  have hq : ProbLaw (p ∘ swap f) :=
    ⟨fun _ => hp.nonneg _, (Equiv.sum_comp (swap f) p).trans hp.mass⟩
  have hu := (abs_le.mp (cost_range hq t K μ g)).2
  have hl := (abs_le.mp (cost_range hp t K μ g)).1
  simp only [blend,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum]
  simp only [Function.comp_apply] at hu
  linarith only [mul_le_mul_of_nonneg_right hu hε.1,mul_le_mul_of_nonneg_right hl hε.1]

theorem blend_affinity (hp : ProbLaw p) (hε : ε ∈ Set.Icc (0:ℝ) 1) (f g : Bool ↪ X) :
    (1-ε)*dist p g + ε*dist (p ∘ swap f) g ≤ dist (blend ε p f) g := by
  unfold dist
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ => sqrt_mix (hp.nonneg _) (hp.nonneg _)
    (hp.nonneg _) (hp.nonneg _) hε

theorem apart_mono (hd : Apart f g) (hp : ProbLaw p) (hε : ε ∈ Set.Icc (0:ℝ) 1)
    (ht : 0 < t) (K μ : ℝ) :
    score t K μ p g ≤ score t K μ (blend ε p f) g := by
  have he : dist (p ∘ swap f) g = dist p g := by
    refine Fintype.sum_equiv (swap f) _ _ ?_
    intro σ
    simp only [travel,affinityAt,Function.comp_apply,swap_comm hd]
  have hk := blend_affinity hp hε f g
  rw [he] at hk
  have hl : dist p g ≤ dist (blend ε p f) g := by linarith only [hk]
  have hdg (σ : Config X) (i) : swap f σ (g i) = σ (g i) := by
    change σ (Equiv.swap _ _ _) = _
    rw [Equiv.swap_apply_of_ne_of_ne (hd.symm i _) (hd.symm i _)]
  have hh : (∑ σ, p (swap f σ) * fee t K μ g σ) = ∑ σ, p σ * fee t K μ g σ := by
    refine Fintype.sum_equiv (swap f) _ _ ?_
    intro σ
    simp only [fee,hdg]
  unfold score
  simp only [blend,add_mul,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum,hh]
  linarith only [mul_le_mul_of_nonneg_left hl ht.le]

theorem contact_loss (hp : ProbLaw p) (hε : ε ∈ Set.Icc (0:ℝ) 1) (ht : 0 < t) (K μ : ℝ)
    (f g : Bool ↪ X) :
    score t K μ p g - 3 * scale t K μ * ε * contact f g ≤ score t K μ (blend ε p f) g := by
  have hs := scale_nonneg t K μ
  have ha := hε.1
  by_cases h : Apart f g
  · exact (sub_le_self _ (mul_nonneg (by positivity) (contact_nonneg ..))).trans
      (apart_mono h hp hε ht K μ)
  have h₁ : 0 ≤ dist (p ∘ swap f) g := Finset.sum_nonneg fun _ _ => travel_nonneg ..
  have h₂ : dist p g ≤ 1 := travel_sum_le hp _
  have hl : dist p g - ε ≤ dist (blend ε p f) g := by
    linarith only [blend_affinity hp hε f g,mul_nonneg ha h₁,mul_le_mul_of_nonneg_left h₂ ha]
  have h₃ : t ≤ scale t K μ := (le_abs_self _).trans
    (le_trans (le_add_of_nonneg_right (abs_nonneg K)) (le_add_of_nonneg_right (abs_nonneg μ)))
  unfold score
  linarith only [blend_fee hp hε t K μ f g, mul_le_mul_of_nonneg_left hl ht.le,
    mul_le_mul_of_nonneg_right h₃ ha,
    mul_le_mul_of_nonneg_left (contact_ge h) (show 0 ≤ scale t K μ * ε by positivity)]

end Switch

end XY.Square
