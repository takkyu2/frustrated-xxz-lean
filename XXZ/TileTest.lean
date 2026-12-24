module

public import XXZ.TileFloor
public import XXZ.TestSignal

/-!
# Mean directional test on edges not crossing a seam
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Selection

open Switch XY.Square.Dynamic Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {X ι : Type} [Fintype X] [Fintype ι] {L : ℕ}
variable {t K μ h E : ℝ}


theorem Floor.ensemble (hf : Floor t K μ h E L) (hh : 0 < h) (f : Site L → X)
    (hi : Function.Injective f) (v : ι → Wave X) (hv : ∑ α, mass (v α) = 1)
    (π : Equiv.Perm (Site L)) (a : ι → Site L → ℝ) {D : ℝ}
    (ha : ∀ i, (∑ α, (a α i)^2 * mass (v α)) ≤ D) :
    E + h * (∑ i, (moment (family v) (pauliX (f i))).re) +
    h * (∑ i, ∑ α, a α i * ((ev (v α) (pauliX (f i))).re - (ev (v α) (pauliX (f (π i)))).re)) ≤
    total t K μ L (fun w => family v (relabel f w)) + 32*h*(volume L * D) := by
  have he : (fun w => family v (relabel f w)) = ∑ α, fun w => pureMoments (v α) (relabel f w) := by
    ext w : 1
    simp only [family,Finset.sum_apply]
  have hv' := sum_le_sum (s := univ) fun α _ => hf.gradient hh ⟨f,hi⟩ (v α) π (a α)
  simp only [Function.Embedding.coeFn_mk,sum_add_distrib,← mul_sum,hv,mul_one,
    mul_assoc (32*h),sum_mul] at hv'
  rw [he,sum_total]
  simp only [moment_family,Complex.re_sum]
  rw [sum_comm (f := fun i α => (ev (v α) (pauliX (f i))).re),
    sum_comm (f := fun i α => a α i * ((ev (v α) (pauliX (f i))).re - (ev (v α) (pauliX (f (π i)))).re))]
  refine hv'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  rw [sum_comm]
  simpa [volume] using sum_le_sum (s := univ) (fun i _ => ha i)

open Pulse Expansion Real
variable {η : State} {A B : Spot} {q : Box t K μ}
variable {κ : Type} [Fintype κ] {ε C z : ℝ}

variable {a : Series t K μ η} {F : ℕ → Spot}
variable {u : κ → Waves a} {r : ℝ}

open Coins
variable {D : ℝ}
variable {s : Scale κ C}

instance (priority := high) outcomeFintype (κ : Type) [Fintype κ] (n : ℕ) :
    Fintype (Outcome κ n) := inferInstance

def tile (a : Series t K μ η) (L : ℕ) (p : ℕ × ℕ) := pos a p ∘ (liftSite L)

def tiled (s : Scale κ C) (u : κ → Waves a) (L : ℕ) (p : ℕ × ℕ) : Table (Site L) :=
  fun w => family (tests s u p) (relabel (tile a L p) w)

def placed (s : Scale (Site L) C) (u : Site L → Waves a) (b : Bool) (r : ℝ) (p : ℕ × ℕ)
    (α : Outputs s p) (j : Site L) :=
  if seam L j b then 0 else r * coef s u p α j

variable {g : Site L → Waves a} {l : Scale (Site L) C}

theorem Bundle.placed_cost (hg : Bundle a g C) (l : Scale (Site L) C) (b : Bool) (r : ℝ)
    (p : ℕ × ℕ) (j : Site L) :
    ∑ α, placed l g b r p α j ^ 2 * mass (tests l g p α) ≤ r^2*(8*C) := by
  by_cases he : seam L j b
  · have hc : 0 ≤ C := (mass_nonneg _).trans (hg.bound j 0)
    simpa [placed,he] using (show 0 ≤ r^2*(8*C) by positivity)
  simp only [placed,ite_eq_right he,mul_pow,mul_assoc,← mul_sum]
  exact mul_le_mul_of_nonneg_left (hg.coef_cost l p j) (sq_nonneg _)

def contrast (l : Scale (Site L) C) (g : Site L → Waves a) (b : Bool) (r : ℝ)
    (p : ℕ × ℕ) (j : Site L) :=
  ∑ α, placed l g b r p α j * ((ev (tests l g p α) (pauliX (tile a L p j))).re -
    (ev (tests l g p α) (pauliX (tile a L p (j + project L (step b))))).re)

theorem Floor.trial (hf : Floor t K μ h E L) (hh : 0 < h) (hg : Bundle a g C)
    (l : Scale (Site L) C) (b : Bool) (r : ℝ) :
    ∀ᶠ p in iter, E + h * (∑ i, (moment (family (tests l g p)) (pauliX (tile a L p i))).re) +
    h * (∑ i, contrast l g b r p i) ≤
    total t K μ L (tiled l g L p) + 32*h*(volume L * (r^2*(8*C))) := by
  filter_upwards [(a.grows.comp iter_i).eventually (project_eventually_injective (liftSite L))]
    with p hp
  exact hf.ensemble hh (tile a L p) hp (tests l g p) (hg.tests_unit l p) (Equiv.addRight (project L (step b))) (placed l g b r p)
    (hg.placed_cost l b r p)


end XY.Square.Selection
