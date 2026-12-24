module

public import XXZ.FlipZero

/-!
# Combining a finite array of low-energy vectors with the selected ground vector
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Selection

open Switch XY.Square.Dynamic Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

open Pulse Expansion Real
variable {t K μ : ℝ} {η : State} {A B : Spot} {q : Box t K μ}
variable {X : Type} [Fintype X] {κ : Type} [Fintype κ] {ε C z : ℝ}

variable {a : Series t K μ η} {F : ℕ → Spot}
variable {ι : Type} [Fintype ι] {u : κ → Waves a} {r : ℝ}


structure Bundle (a : Series t K μ η) (u : κ → Waves a) (C : ℝ) : Prop where
  bound : ∀ j i, mass (u j i) ≤ C
  small : ∀ j, Tendsto (fun i => (ev (u j i) (a.p i).H).re) atTop (𝓝 0)
  near : ∀ j, ∃ x, LocalSeq a x (u j)

def budget (κ : Type) [Fintype κ] (C r : ℝ) := r^2 * ((Fintype.card κ:ℝ) * C)

def entries (a : Series t K μ η) (u : κ → Waves a) (r : ℝ) (i : ℕ) :=
  installed (a.p i) r (fun j => u j i)

def reserve (a : Series t K μ η) (u : κ → Waves a) (r : ℝ) (i : ℕ) :=
  √(1 - r^2 * ∑ j, mass (u j i))

structure Smooth (a : Series t K μ η) (v : ∀ i, ι → Wave (Site (a.p i).L)) : Prop where
  unit : ∀ i, ∑ j, mass (v i j) = 1
  swap : ∀ x y, Tendsto (fun i => ∑ σ, fault (family (v i)) σ (stride a.p x y i σ))
    atTop (𝓝 0)
  flip : ∀ x, Tendsto (fun i => ∑ σ, fault (family (v i)) σ
    (flipPerm (project (a.p i).L x) σ)) atTop (𝓝 0)

theorem Bundle.cost (hu : Bundle a u C) (r : ℝ) (i : ℕ) :
    r^2 * ∑ j, mass (u j i) ≤ budget κ C r := by
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  simpa using sum_le_sum (s := univ) (fun j _ => hu.bound j i)

theorem reserve_le (a : Series t K μ η) (u : κ → Waves a) (r : ℝ) (i : ℕ) :
    (reserve a u r i)^2 ≤ 1 := by
  rw [reserve,sq_le_one_iff_abs_le_one,abs_of_nonneg (sqrt_nonneg _),sqrt_le_one]
  exact sub_le_self _ (mul_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => mass_nonneg _))

theorem Bundle.reserve_lb (hu : Bundle a u C) (hr : budget κ C r ≤ 1/2) (i : ℕ) :
    1/2 ≤ reserve a u r i := by
  apply le_sqrt_of_sq_le
  linarith only [hu.cost r i,hr]

theorem Bundle.entry_scalar (hu : Bundle a u C) (hc : condensate η = z^2)
    (hz : (amplitude η).re = z) (r : ℝ) (j : Option κ) :
    ScalarAt a (fun i => entries a u r i j) z := by
  cases j with
  | none =>
    have hv : ScalarAt a (fun i => (a.p i).v) z := fun b => a.scalar b hc hz
    exact hv.scale (reserve_le a u r)
  | some j =>
    obtain ⟨x,hx⟩ := hu.near j
    exact (hx.scalar hc hz).scale (r := fun _ => r) (C := r^2) (fun _ => le_rfl)

theorem Bundle.smooth (hu : Bundle a u C) (ht : 0 < t) (hc : condensate η = z^2)
    (hz : (amplitude η).re = z) (hp : 0 < z) (hr : budget κ C r ≤ 1) :
    Smooth a (entries a u r) := by
  have hn (i) := (hu.cost r i).trans hr
  have hf : Flow a.p (fun i => family (entries a u r i)) :=
    installed_flow a (fun i j => u j i) hn hu.small
  refine ⟨fun i => installed_unit _ (hn i),hf.fault_zero ht,hf.flip_zero ht hp ?_⟩
  unfold SmallRadius
  simp only [radius_family]
  simpa only [sum_const_zero] using tendsto_finsetSum univ (fun j _ =>
    hu.entry_scalar hc hz r j false)

omit [Fintype κ] in
theorem shadows {x : κ → Cell} (hs : ∀ j, Shadow a A (x j) C (u j)) :
    Bundle a u C :=
  ⟨fun j => (hs j).bound,fun j => (hs j).zero,fun j => ⟨_,(hs j).toLocalSeq⟩⟩


end XY.Square.Selection
