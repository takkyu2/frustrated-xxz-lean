module

public import XXZ.MatrixRead

/-!
# Order of limits for a vanishing array of auxiliary vectors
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

open Coins
variable {D : ℝ}

structure Scale (κ : Type) [Fintype κ] (C : ℝ) where
  r : ℕ → ℝ
  n : ℕ → ℕ
  positive : ∀ k, 0 < r k
  length : ∀ k, 0 < n k
  small : ∀ k, budget κ C (r k) ≤ 1/2
  tends : Tendsto (fun k => budget κ C (r k)) atTop (𝓝 0)
  tail : ∀ k, 4/(n k:ℝ) ≤ (r k)^2*C

theorem scale_exists (κ : Type) [Fintype κ] (hc : 0 < C) : Nonempty (Scale κ C) := by
  choose s hs hb using fun k : ℕ => small_budget_exists κ C
    (show (0:ℝ) < min (1/2) (1/(k+1:ℝ)) by positivity)
  have hn (k) : ∃ n : ℕ, 0 < n ∧ 4/(n:ℝ) ≤ (s k)^2*C := by
    have h := hs k
    obtain ⟨n,hn⟩ := exists_nat_gt (4/((s k)^2*C))
    have hp : (0:ℝ) < n := lt_of_le_of_lt (by positivity) hn
    refine ⟨n,by exact_mod_cast hp,?_⟩
    rw [div_le_iff₀ hp,mul_comm]
    exact ((div_lt_iff₀ (by positivity)).mp hn).le
  choose n hp ht using hn
  refine ⟨s,n,hs,hp,fun k => (le_min_iff.mp (hb k)).1,?_,ht⟩
  exact squeeze_zero (fun k => by unfold budget; positivity)
    (fun k => (le_min_iff.mp (hb k)).2) tendsto_one_div_add_atTop_nhds_zero_nat

variable (s : Scale κ C) (u : κ → Waves a)

abbrev Outputs (s : Scale κ C) (z : ℕ × ℕ) := Outcome κ (s.n z.1)

def columns (z : ℕ × ℕ) := entries a u (s.r z.1) z.2

def tests (z : ℕ × ℕ) := report (s.n z.1) (columns s u z)

def coef (z : ℕ × ℕ) (α : Outputs s z) (j : κ) :=
  out (α j) / (reserve a u (s.r z.1) z.2 * s.r z.1)

variable {u}

theorem Bundle.columns_unit (hu : Bundle a u C) (z : ℕ × ℕ) :
    ∑ j, mass (columns s u z j) = 1 :=
  installed_unit _ ((hu.cost _ z.2).trans ((s.small z.1).trans (by norm_num)))

theorem Bundle.tests_unit (hu : Bundle a u C) (z : ℕ × ℕ) :
    ∑ α, mass (tests s u z α) = 1 :=
  report_unit _ (hu.columns_unit s z)

theorem Bundle.coef_cost (hu : Bundle a u C) (z : ℕ × ℕ) (j : κ) :
    ∑ α, (coef s u z α j)^2 * mass (tests s u z α) ≤ 8*C := by
  let r := s.r z.1
  let p := reserve a u r z.2
  have hr : 0 < r := s.positive _
  have hp : 1/2 ≤ p := hu.reserve_lb (s.small _) _
  have hp' : 0 < p := by linarith
  have hc : 0 ≤ C := (mass_nonneg _).trans (hu.bound j z.2)
  simp only [coef,div_pow,div_mul_eq_mul_div,← sum_div]
  rw [div_le_iff₀ (show 0 < (p*r)^2 by positivity)]
  apply (report_cost (hu.columns_unit s z) (s.length _) j).trans
  change mass ((r:ℂ) • u j z.2) + _ ≤ 8*C*(p*r)^2
  rw [mass_smul,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  apply (add_le_add (mul_le_mul_of_nonneg_left (hu.bound j z.2) (sq_nonneg _)) (s.tail z.1)).trans
  have hpp : (1/2:ℝ)^2 ≤ p^2 := by gcongr
  change r^2*C+r^2*C ≤ _
  linarith only [mul_le_mul_of_nonneg_right hpp (show 0 ≤ 8*C*r^2 by positivity)]

def Regular (a : Series t K μ η) (u : κ → Waves a) {C : ℝ} (s : Scale κ C) :=
  ∀ k, Smooth a (entries a u (s.r k))

theorem Bundle.regular (hu : Bundle a u C) (ht : 0 < t) (hc : condensate η = z^2)
    (hz : (amplitude η).re = z) (hp : 0 < z) : Regular a u s :=
  fun k => hu.smooth ht hc hz hp ((s.small k).trans (by norm_num))


end XY.Square.Selection
