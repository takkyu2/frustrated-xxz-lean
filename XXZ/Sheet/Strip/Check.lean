module

public import XXZ.Sheet.Strip.Relative

/-!
# Column certificates

A verified raw column extends to a stationary channel. Its distinguished
outcome has probability at least the stated lower bound for every virtual
input, including inputs entangled with earlier columns.
-/
@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate

namespace SquareBand

namespace Strip

open Matrix Finset
open scoped MatrixOrder

variable {d f k : Type} [Fintype d] [DecidableEq d] [Fintype f] [Fintype k]

structure Check (t : f → Mat d) (ρ : Mat d) (p r : d → ℝ) (e δ s : ℝ) : Prop where
  input : ρ.PosSemidef
  unitIn : ρ.trace = 1
  unitOut : ∑ i, p i = 1
  root : ∀ i, 0 < r i
  enclosure : ∀ i, r i ^ 2 ≤ p i
  defect : ∀ i, ∑ j, |(gram t - 1) i j| ≤ e
  drift : ∀ i, ∑ j, |(push t ρ - diagonal p) i j| / (r i * r j) ≤ δ
  nonneg : 0 ≤ δ
  scaleIn : s^2 * (1 + e) ≤ 1
  scaleOut : s^2 * (1 + δ) ≤ 1
  small : e ≤ 1

structure Protected (K : k → f → Mat d) (ρ σ : Mat d) (mark : k) (a : ℝ)
    : Prop extends Flow K ρ σ where
  lower : (gram (K mark) - a • (1 : Mat d)).PosSemidef
  nonneg : 0 ≤ a

theorem Check.realize [DecidableEq f] {t : f → Mat d} {ρ : Mat d}
    {p r : d → ℝ} {e δ s : ℝ} (h : Check t ρ p r e δ s) (a : f) :
    ∃ K : Option (d × d) → f → Mat d,
      Protected K ρ (diagonal p) none (s^2 * (1-e)) ∧ ∀ i, K none i = s • t i := by
  have hs : (diagonal p).PosSemidef :=
    PosSemidef.diagonal fun i => (sq_nonneg _).trans (h.enclosure i)
  have ht : (diagonal p).trace = 1 := by simpa using h.unitOut
  have hb := gram_shrink (gram_positive t).isHermitian h.defect h.scaleIn
  have hc := relative ((push_positive t h.input).isHermitian.sub hs.isHermitian)
    h.nonneg h.root h.enclosure h.drift
  obtain ⟨K,hk,hm⟩ := repair a t ρ (diagonal p) h.unitIn hs ht s hb
    (shrink hs hc h.scaleOut)
  refine ⟨K, ⟨hk, ?_, mul_nonneg (sq_nonneg _) (sub_nonneg.mpr h.small)⟩, hm⟩
  rw [funext hm, gram_scale]
  exact gram_loss (gram_positive t).isHermitian h.defect s

omit [DecidableEq d] in
theorem trace_positive {X Y : Mat d} (hx : X.PosSemidef) (hy : Y.PosSemidef) :
    0 ≤ (X * Y).trace := by
  let b := CFC.sqrt Y
  have he : bᴴ = b := (nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Y)).isHermitian
  have hb : b * b = Y := CFC.sqrt_mul_sqrt_self Y hy.nonneg
  have hh := (hx.mul_mul_conjTranspose_same b).trace_nonneg
  rw [he, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hb] at hh
  exact hh

theorem Protected.probability {K : k → f → Mat d} {ρ σ τ : Mat d} {m : k} {a : ℝ}
    (h : Protected K ρ σ m a) (ht : τ.PosSemidef) :
    a * τ.trace ≤ (push (K m) τ).trace := by
  have hh := trace_positive ht h.lower
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, trace_sub, trace_smul,
    smul_eq_mul, sub_nonneg, ← trace_push] at hh
  exact hh

end Strip

end SquareBand
