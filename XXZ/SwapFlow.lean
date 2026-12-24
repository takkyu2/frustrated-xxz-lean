module

public import XXZ.ExchangeFlow

/-!
# From nearest neighbours to arbitrary fixed transpositions
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Selection

open Switch XY.Square.Dynamic Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {t K μ : ℝ} {p : ℕ → Box t K μ} {m : ∀ i, Table (Site (p i).L)}

open Real
variable {T U : Perm p} {x y z : Cell}

theorem Aligned.congr (h : Aligned (p := p) m T) (he : ∀ᶠ i in atTop, T i = U i) :
    Aligned (p := p) m U := by
  constructor
  · intro k hk hv
    refine Tendsto.congr' ?_ (h.1 k hk hv)
    filter_upwards [he] with i hi
    simp only [hi]
  · refine Tendsto.congr' ?_ h.2
    filter_upwards [he] with i hi
    simp only [hi]

theorem Flow.self (h : Flow p m) (x : Cell) : Aligned (p := p) m (stride p x x) := by
  have he : stride p x x = (fun _ => Equiv.refl _) := by ext i σ j; simp [stride,across,Diag.flip]
  rw [he]
  refine ⟨fun _ _ hv => hv,?_⟩
  have hu (i) : Switch.expect (Diag.prob (m i)) (fun σ => Switch.deviation (m i) σ σ) = 0 := by
    apply sum_eq_zero
    intro σ _
    have hh := Switch.deviation_product (h.rep i) σ σ
    rw [Switch.affinityAt,mul_self_sqrt (Diag.nonneg (h.rep i) σ)] at hh
    exact hh.trans (sub_self _)
  exact (tendsto_const_nhds (x := (0:ℝ))).congr' (Eventually.of_forall fun i => (hu i).symm)

theorem Flow.trans (h : Flow p m) (ht : Aligned (p := p) m T) (hu : Aligned (p := p) m U) :
    Aligned (p := p) m (fun i => (T i).trans (U i)) := by
  refine ⟨fun k hk hv => ht.1 (fun i => k i ∘ U i) (fun i σ => hk i (U i σ)) (hu.1 k hk hv),?_⟩
  have hv := ht.1 (fun i σ => Switch.deviation (m i) σ (U i σ))
    (fun i => Switch.deviation_test (h.rep i) (U i)) hu.2
  have ht' := ht.2
  unfold Null at ht' hv ⊢
  have hz := Tendsto.const_mul (2:ℝ) (Tendsto.add ht' hv)
  rw [add_zero,mul_zero] at hz
  refine squeeze_zero (fun i => Switch.expect_nonneg (h.prob i).nonneg
    (Switch.deviation_test (h.rep i) ((T i).trans (U i)))) ?_ hz
  intro i
  unfold Switch.expect
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun σ _ => ?_
  rw [← mul_add,mul_left_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left (Switch.deviation_triangle (h.rep i) _ _ _) ((h.prob i).nonneg σ)

theorem Flow.link (h : Flow p m) (ht : 0 < t) (x : Cell) (a : Bool) :
    Aligned (p := p) m (stride p x (x + step a)) := by
  apply (h.edge_aligned ht (fun i => project (p i).L x) a).congr
  exact Eventually.of_forall fun i => by simp only [stride,across,project_add]; rfl

theorem Aligned.symm (h : Aligned (p := p) m (stride p x y)) :
    Aligned (p := p) m (stride p y x) := by
  apply h.congr
  exact Eventually.of_forall fun i => by ext σ j; simp [stride,across,Diag.flip,Equiv.swap_comm]

theorem Flow.chain (h : Flow p m) (hx : Aligned (p := p) m (stride p x y))
    (hy : Aligned (p := p) m (stride p y z)) : Aligned (p := p) m (stride p x z) := by
  by_cases he : x = y
  · rwa [he]
  by_cases hf : x = z
  · rw [hf]
    exact h.self _
  apply (h.trans hy (h.trans hx hy)).congr
  filter_upwards [h.grows.eventually (project_eventually_eq x y),
    h.grows.eventually (project_eventually_eq x z)] with i hu hv
  ext σ j
  have hw := Equiv.swap_mul_swap_mul_swap (mt hu he) (mt hv hf)
  rw [Equiv.swap_comm (project (p i).L z)] at hw
  exact congrArg σ (congrArg (fun q : Equiv.Perm (Site (p i).L) => q j) hw)

theorem Flow.any (h : Flow p m) (ht : 0 < t) (x y : Cell) :
    Aligned (p := p) m (stride p x y) := by
  let f := fun u => Aligned (p := p) m (stride p x u)
  have hs (a : Bool) (z) : f (z + step a) = f z := by
    have hw := h.link ht z a
    exact propext ⟨fun hh => h.chain hh hw.symm,fun hh => h.chain hh hw⟩
  change f y
  rw [constant_of_steps f hs y,← constant_of_steps f hs x]
  exact h.self _

end XY.Square.Selection
