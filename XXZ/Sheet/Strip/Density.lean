module

public import XXZ.Sheet.Strip.Join

/-!
# Positive strip marginals

Tracing both virtual ends gives the physical density matrix. A general
observable is bounded on all discarded outcomes at once. Only the
distinguished outcome needs an explicit tensor contraction.
-/
@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate

namespace SquareBand

namespace Strip

open Matrix Finset
open scoped MatrixOrder

variable {d f k : Type} [Fintype d] [Fintype f] [Fintype k]

def density (t : f → Mat d) (ρ : Mat d) : Mat f :=
  Matrix.of fun i j => ((t i)ᴴ * ρ * t j).trace

def state (K : k → f → Mat d) (ρ : Mat d) : Mat f := ∑ q, density (K q) ρ

theorem density_trace (t : f → Mat d) (ρ : Mat d) :
    (density t ρ).trace = (push t ρ).trace := by
  rw [push, trace_sum, Matrix.trace]
  rfl

omit [Fintype f] in
theorem density_scale (t : f → Mat d) (ρ : Mat d) (s : ℝ) :
    density (fun i => s • t i) ρ = s^2 • density t ρ := by
  ext i j
  simp only [density, Matrix.of_apply, conjTranspose_smul, star_trivial, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, ← sq, trace_smul, Matrix.smul_apply]

omit [Fintype f] in
theorem density_positive (t : f → Mat d) {ρ : Mat d} (h : ρ.PosSemidef) :
    (density t ρ).PosSemidef := by
  let a := CFC.sqrt ρ
  let X : Matrix (d × d) f ℝ := Matrix.of fun p i => (a * t i) p.1 p.2
  have ha : aᴴ = a := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)).isHermitian
  have he : a * a = ρ := CFC.sqrt_mul_sqrt_self ρ h.nonneg
  have hx (i j : f) : (t i)ᴴ * ρ * t j = (a * t i)ᴴ * (a * t j) := by
    rw [conjTranspose_mul, ha, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc a, he]
  convert posSemidef_conjTranspose_mul_self X using 1
  ext i j
  rw [density, Matrix.of_apply, hx, Matrix.trace, Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [X, diag_apply, Matrix.mul_apply, conjTranspose_apply, star_trivial, Matrix.of_apply]
  rw [sum_comm]

omit [Fintype f] in
theorem state_positive (K : k → f → Mat d) {ρ : Mat d} (h : ρ.PosSemidef) :
    (state K ρ).PosSemidef := by
  rw [← nonneg_iff_posSemidef, state]
  exact sum_nonneg fun i _ => (density_positive _ h).nonneg

omit [Fintype f] in
theorem remainder_positive (K : k → f → Mat d) {ρ : Mat d} (h : ρ.PosSemidef) (m : k) :
    (state K ρ - density (K m) ρ).PosSemidef := by
  rw [← nonneg_iff_posSemidef, sub_nonneg, state]
  exact single_le_sum (fun i _ => (density_positive _ h).nonneg) (mem_univ m)

variable [DecidableEq d] {K : k → f → Mat d} {ρ σ : Mat d}

theorem Flow.state_trace (h : Flow K ρ σ) :
    (state K ρ).trace = σ.trace := by
  rw [state, trace_sum, ← h.transport, trace_sum]
  exact sum_congr rfl fun i _ => density_trace _ _

theorem Protected.error [DecidableEq f] {m : k} {a : ℝ} (h : Protected K ρ σ m a)
    (hρ : ρ.PosSemidef) (hr : ρ.trace = 1) (hs : σ.trace = 1)
    {A : Mat f} {c : ℝ} (hc : 0 ≤ c) (ha : (c • (1 : Mat f) - A).PosSemidef) :
    (state K ρ * A).trace ≤ (density (K m) ρ * A).trace + c * (1 - a) := by
  have h₁ := trace_positive (remainder_positive K hρ m) ha
  have h₂ := h.probability hρ
  rw [hr, mul_one, ← density_trace] at h₂
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.sub_mul, trace_sub, trace_smul,
    trace_sub, trace_sub, smul_eq_mul, h.toFlow.state_trace, hs] at h₁
  linarith [mul_le_mul_of_nonneg_left h₂ hc]

theorem Protected.evaluate [DecidableEq f] {m : k} {a : ℝ} (h : Protected K ρ σ m a)
    (hρ : ρ.PosSemidef) (hr : ρ.trace = 1) (hs : σ.trace = 1)
    {A : Mat f} {c : ℝ} (hc : 0 ≤ c) (ha : (c • (1 : Mat f) - A).PosSemidef)
    {t : f → Mat d} {s : ℝ} (hm : ∀ i, K m i = s • t i) :
    (state K ρ * A).trace ≤ s^2 * (density t ρ * A).trace + c * (1 - a) := by
  have hh := h.error hρ hr hs hc ha
  rwa [funext hm, density_scale, Matrix.smul_mul, trace_smul, smul_eq_mul] at hh

end Strip

end SquareBand
