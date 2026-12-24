module

public import XXZ.DiagTrace

/-!
# Passing the angular error to the limit and normalizing an array of test vectors
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Selection

open Switch XY.Square.Dynamic Matrix Finset
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {t K μ : ℝ} {p : ℕ → Box t K μ} {m : ∀ i, Table (Site (p i).L)}

variable {κ : Type} [Fintype κ] {η : State} {C z r : ℝ}
open Real


theorem Flow.fault_zero (h : Flow p m) (ht : 0 < t) (x y : Cell) :
    Tendsto (fun i => ∑ σ, fault (m i) σ (stride p x y i σ)) atTop (𝓝 0) := by
  have he := (h.any ht x y).2
  unfold Null at he
  refine squeeze_zero (fun i => sum_nonneg fun _ _ => fault_nn ..)
    (fun i => fault_sum (h.unit i) (stride p x y i)) ?_
  simpa only [mul_zero,sqrt_zero] using (he.const_mul 2).sqrt

theorem Flow.faults_zero (h : Flow p m) (ht : 0 < t) (x : κ → Cell) (b : Bool) :
    Tendsto (fun i => ∑ σ, faults (m i) (project (p i).L ∘ x) b σ) atTop (𝓝 0) := by
  refine squeeze_zero (fun i => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => fault_nn ..)
    (fun i => faults_total (m i) (project (p i).L ∘ x) b) ?_
  have hu := tendsto_finsetSum univ fun j _ => tendsto_finsetSum univ fun k _ =>
    h.fault_zero ht (x j) (x k)
  simp only [sum_const_zero] at hu
  exact hu

theorem Box.modulus_eq (p : Box t K μ) : modulus p.v = p.v := by
  funext σ
  have he : ((p.v σ).re : ℂ) = p.v σ := by
    rw [Complex.re_eq_add_conj,p.real σ]
    ring
  change (‖p.v σ‖ : ℂ) = p.v σ
  conv => lhs; rw [← he,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (p.nn σ)]
  exact he

def part (κ : Type) [Fintype κ] (C : ℝ) := (√((Fintype.card κ : ℝ) * C))⁻¹

def installed (p : Box t K μ) (r : ℝ) (u : κ → Wave (Site p.L)) : Option κ → Wave (Site p.L)
  | some j => (r:ℂ) • u j
  | none => (√(1 - r^2 * ∑ j, mass (u j)) : ℂ) • p.v

theorem installed_unit {q : Box t K μ} (u : κ → Wave (Site q.L))
    (hr : r^2 * ∑ j, mass (u j) ≤ 1) :
    ∑ j, mass (installed q r u j) = 1 := by
  rw [Fintype.sum_option]
  simp only [installed,mass_smul,Complex.norm_real,Real.norm_eq_abs,sq_abs,q.unit,mul_one,
    sq_sqrt (sub_nonneg.mpr hr),← mul_sum]
  ring

theorem installed_debt (q : Box t K μ) (r : ℝ) (u : κ → Wave (Site q.L)) :
    debt q (family (installed q r u)) = r^2 * ∑ j, (ev (u j) q.H).re := by
  have he : ev q.v q.H = 0 := by rw [← br_ev,show q.H *ᵥ q.v = 0 from q.ground,br_zero]
  rw [debt_family,Fintype.sum_option]
  simp only [installed,ev_scale,he,Complex.norm_real,Real.norm_eq_abs,sq_abs,smul_zero,
    Complex.zero_re,zero_add,Complex.real_smul,Complex.re_ofReal_mul,← mul_sum]

theorem installed_flow (a : Series t K μ η)
    (u : ∀ i, κ → Wave (Site (a.p i).L))
    (hn : ∀ i, r^2 * ∑ j, mass (u i j) ≤ 1)
    (he : ∀ j, Tendsto (fun i => (ev (u i j) (a.p i).H).re) atTop (𝓝 0)) :
    Flow a.p (fun i => family (installed (a.p i) r (u i))) := by
  refine ⟨a.grows,a.small,fun i => normalized (installed_unit (u i) (hn i)),?_⟩
  simp only [installed_debt]
  simpa only [sum_const_zero,mul_zero] using
    (tendsto_finsetSum univ fun j _ => he j).const_mul (r^2)

theorem part_ok [Nonempty κ] {X : Type} [Fintype X] {u : κ → Wave X}
    (hc : 0 < C) (h : ∀ j, mass (u j) ≤ C) :
    (part κ C)^2 * ∑ j, mass (u j) ≤ 1 := by
  have hp : 0 < (Fintype.card κ : ℝ)*C := by positivity
  rw [part,inv_pow,sq_sqrt hp.le,inv_mul_le_iff₀ hp,mul_one]
  simpa using sum_le_sum (s := univ) (fun j _ => h j)


end XY.Square.Selection
