module

public import XXZ.SingleSwap

/-!
# Quasi-invariance and angular control for every sequence at the spectral bottom
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Selection

open Switch XY.Square.Dynamic Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {t K μ : ℝ} {p : ℕ → Box t K μ} {m : ∀ i, Table (Site (p i).L)}

structure Flow (p : ℕ → Box t K μ) (m : ∀ i, Table (Site (p i).L)) : Prop where
  grows : Tendsto (fun i => (p i).L) atTop atTop
  small : Tendsto (fun i => (p i).ε) atTop (𝓝 0)
  unit : ∀ i, m i ∈ ensembles (Site (p i).L)
  vanishes : Tendsto (fun i => debt (p i) (m i)) atTop (𝓝 0)

abbrev Law (p : ℕ → Box t K μ) := ∀ i, Config (Site (p i).L) → ℝ
abbrev Perm (p : ℕ → Box t K μ) := ∀ i, Equiv.Perm (Config (Site (p i).L))

def Null (P k : Law p) :=
  Tendsto (fun i => Switch.expect (P i) (k i)) atTop (𝓝 0)

def Aligned (m : ∀ i, Table (Site (p i).L)) (T : Perm p) :=
  (∀ k : Law p, (∀ i, Switch.TestFn (k i)) → Null (p := p) (fun i => Diag.prob (m i)) k →
    Null (p := p) (fun i => Diag.prob (m i)) (fun i => k i ∘ T i)) ∧
  Null (p := p) (fun i => Diag.prob (m i)) (fun i σ => Switch.deviation (m i) σ (T i σ))

def stride (p : ℕ → Box t K μ) (x y : Cell) : Perm p := fun i => across x y (p i).L

variable {P B : Law p} {T U : Perm p}

theorem Null.travel (hv : Null (p := p) P B) (hp : ∀ i, Switch.ProbLaw (P i))
    (hk : ∀ i, Switch.TestFn (B i)) (T : Perm p) :
    Null (p := p) (fun i => Switch.travel (P i) (T i)) B := by
  refine squeeze_zero (fun i => Switch.expect_nonneg (Switch.travel_nonneg _ _) (hk i))
    (fun i => Switch.expect_cs (hp i) (hk i) (T i)) ?_
  simpa using (show Tendsto _ _ _ from (Tendsto.sqrt hv).mul_const (Real.sqrt 2))

theorem Flow.prob (h : Flow p m) (i : ℕ) : Switch.ProbLaw (Diag.prob (m i)) :=
  Switch.prob_law (h.unit i)

theorem Flow.rep (h : Flow p m) (i : ℕ) : Rep (m i) := ensemble_family (h.unit i)

def crossEdge (p : ℕ → Box t K μ) (y : ∀ i, Site (p i).L) (a : Bool) : Perm p :=
  fun i => swap (edge (p i).L (y i) a)

theorem Flow.transfer (h : Flow p m) (ht : 0 < t) (y : ∀ i, Site (p i).L) (a : Bool)
    (hk : ∀ i, Switch.TestFn (B i))
    (hv : Null (p := p) (fun i => Switch.travel (Diag.prob (m i)) (crossEdge p y a i)) B) :
    Null (p := p) (fun i => Diag.prob (m i)) B := by
  let v (i) := Switch.expect (Switch.travel (Diag.prob (m i)) (crossEdge p y a i)) (B i)
  have he : Tendsto (fun i => v i + 2 * (debt (p i) (m i) + 2*(p i).ε) / t) atTop (𝓝 0) := by
    simpa using (show Tendsto v atTop (𝓝 0) from hv).add
      (((h.vanishes.add (h.small.const_mul 2)).const_mul 2).div_const t)
  have hs := Switch.scale_nonneg t K μ
  refine Switch.compare_vanish (52 * Switch.scale t K μ / t + 2) (by positivity)
    (fun i => Switch.expect_nonneg (h.prob i).nonneg (hk i)) he ?_
  intro i δ hδ
  have hd : δ^2 ∈ Set.Icc (0:ℝ) 1 := ⟨sq_nonneg _,by nlinarith [hδ.1,hδ.2]⟩
  have hb := Switch.compare_expect (h.prob i) hδ (edge (p i).L (y i) a) (hk i)
  have hp := local_profit (p := p i) ht (h.unit i) hd (y i) a
  unfold v crossEdge
  simp only [div_eq_mul_inv] at hp ⊢
  linarith only [hb,hp]

theorem Flow.edge_aligned (h : Flow p m) (ht : 0 < t) (y : ∀ i, Site (p i).L) (a : Bool) :
    Aligned (p := p) m (crossEdge p y a) := by
  constructor
  · intro k hk hv
    apply h.transfer (B := fun i => k i ∘ crossEdge p y a i) ht y a (fun i σ => hk i _)
    have he := hv.travel h.prob hk (crossEdge p y a)
    unfold Null at he ⊢
    apply he.congr' (Eventually.of_forall ?_)
    intro i
    exact Switch.travel_pull _ _ _ (swap_twice _)
  · have hd i := Switch.deviation_test (h.rep i) (crossEdge p y a i)
    apply h.transfer ht y a hd
    refine squeeze_zero (fun i => Switch.expect_nonneg (Switch.travel_nonneg _ _) (hd i))
      (g := fun i => debt (p i) (m i) / t) ?_ ?_
    · intro i
      unfold crossEdge
      rw [Switch.deviation_weighted (h.rep i)]
      exact local_angle ht (h.unit i) _ _
    · simpa using h.vanishes.div_const t

end XY.Square.Selection
