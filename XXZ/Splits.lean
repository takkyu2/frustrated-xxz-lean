module

public import XXZ.PoolLimit

/-!
# Splitting macroscopic mixtures whose mean tends to an extreme state
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Selection

open Switch XY.Square.Dynamic Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

open Pulse Expansion
variable {L : ℕ} {t K μ D : ℝ} {b : Bool} {ω η ξ : State}
  {m : (L : ℕ) → Table (Site L)} {f : ℕ → ℕ}

theorem image_limit {n : (L : ℕ) → Table (Site L)}
    (hw : Extremal t K μ ω) (hm : ∀ L, m L ∈ ensembles (Site L))
    (hn : ∀ L, n L ∈ ensembles (Site L)) {u : ℕ → State} (hu : Tendsto u atTop (𝓝 ω))
    (he : ∀ L, Mid (u L) (image (m L)) (image (n L))) :
    Tendsto (fun L => image (m L)) atTop (𝓝 ω) := by
  apply tendsto_of_subseq_tendsto
  intro f hf
  obtain ⟨η,_,g,hg,hη⟩ := bounded_compact.tendsto_subseq
    (x := fun i => image (m (f i))) fun i => image_bounded (hm _)
  have hv := hf.comp hg.tendsto_atTop
  obtain ⟨ξ,_,k,hk,hξ⟩ := bounded_compact.tendsto_subseq
    (x := fun i => image (n (f (g i)))) fun i => image_bounded (hn _)
  have hl := hv.comp hk.tendsto_atTop
  have hmid : Mid ω η ξ := by
    intro w
    exact tendsto_nhds_unique_of_eventuallyEq (tendsto_pi_nhds.mp (hu.comp hl) _)
      ((((tendsto_pi_nhds.mp hη w).comp hk.tendsto_atTop).add
        (tendsto_pi_nhds.mp hξ w)).div_const 2) (Eventually.of_forall fun i => he _ w)
  have heq := hw.ergodic.2 _ _ (image_ti (m := m) hm hv hη)
    (image_ti (m := n) hn hl hξ) hmid
  have ha : ω = η := by
    funext w
    rw [hmid w,heq]
    ring
  exact ⟨g,ha.symm ▸ hη⟩

variable {P : Pool L}

theorem Pool.image_mix (P : Pool L) : image P.mix = ∑ i, P.p i • image (P.m i) := by
  funext w
  simp only [image_word,block,mix,Finset.sum_apply,Pi.smul_apply,Finset.smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm ..

def Pool.center (P : Pool L) (a : P.ι → ℝ) := ∑ i, P.p i * a i

def Pool.shifted (P : Pool L) (a : P.ι → ℝ) (i : P.ι) :=
  P.p i * (1 + (a i - P.center a)/2)

theorem Pool.weight {a : P.ι → ℝ} (h : ∀ i, |a i| ≤ (1:ℝ)) :
    ∀ i, 0 ≤ P.shifted a i := by
  have hu : P.center a ≤ 1 := by
    refine le_trans ?_ P.unit.le
    exact sum_le_sum fun i _ => mul_le_of_le_one_right (P.nn i) (abs_le.mp (h i)).2
  exact fun i => mul_nonneg (P.nn i) (by linarith [(abs_le.mp (h i)).1])

theorem Pool.shifted_total (P : Pool L) (a : P.ι → ℝ) : ∑ i, P.shifted a i = 1 := by
  simp only [shifted,mul_add,mul_one,← mul_div_assoc,mul_sub,sum_add_distrib,sum_sub_distrib,
    ← sum_div,← sum_mul,P.unit,center]
  ring

def Pool.tilt (P : Pool L) (a : P.ι → ℝ) (h : ∀ i, |a i| ≤ 1) : Pool L :=
  {P with p := P.shifted a,nn := P.weight h,unit := P.shifted_total a}

theorem Pool.mid (a : P.ι → ℝ) (h : ∀ i, |a i| ≤ 1) :
    Mid (image P.mix) (image (P.tilt a h).mix)
      (image (P.tilt (-a) (by simpa using h)).mix) := by
  have hv : P.center (-a) = -P.center a := by simp [center]
  intro w
  rw [P.image_mix,(P.tilt _ _).image_mix,(P.tilt _ _).image_mix]
  simp only [tilt,Finset.sum_apply,Pi.smul_apply]
  change _ = ((∑ i : P.ι, P.shifted a i • image (P.m i) w) +
    (∑ i : P.ι, P.shifted (-a) i • image (P.m i) w)) / 2
  rw [← sum_add_distrib,sum_div]
  apply sum_congr rfl
  intro i _
  simp only [shifted,hv,Pi.neg_apply,Complex.real_smul]
  push_cast
  ring

theorem Pool.variance (a : P.ι → ℝ) (x : ℝ) :
    (∑ i, P.p i * (a i - x)^2) =
      2*(∑ i, P.shifted a i * a i) - 2*P.center a + (P.center a-x)^2 := by
  have he (i) : P.p i * (a i - x)^2 =
      2*(P.shifted a i * a i) + ((P.center a-2*x)-2)*(P.p i*a i) + P.p i*x^2 := by
    unfold shifted
    ring
  simp only [he,sum_add_distrib,← mul_sum,← sum_mul,P.unit,center]
  ring

end XY.Square.Selection
