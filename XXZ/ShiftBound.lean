module

public import XXZ.Horizontal

/-!
# Damping for the transverse-field Hamiltonian on a torus of either parity
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Disk

open NormedSpace
open scoped Matrix.Norms.Operator

variable {t K μ h E β : ℝ} {L : ℕ}

def offset (t K μ h E β : ℝ) (L : ℕ) :=
    changeBasis ((-(β:ℂ)) • hamiltonian t K μ L) +
    ((β:ℂ) * ((E:ℂ) + (h:ℂ)*(volume L:ℂ))) • (1:Op (Site L))

theorem diag_split (h β : ℝ) (L : ℕ) :
    ((β:ℂ) * (h:ℂ)) • horiz (XY.transverse (Site L)) =
    ((β:ℂ) * (h:ℂ) * (volume L:ℂ)) • (1:Op (Site L)) + decay (Site L) (2*β*h) := by
  rw [horiz_transverse]
  ext i j
  by_cases he : i=j
  · subst j
    simp [decay,volume]; ring
  simp [decay,he]

theorem decompose (t K μ h E β : ℝ) (L : ℕ) :
    horiz ((-(β:ℂ)) • gapOp t K μ h E L) = offset t K μ h E β L + decay (Site L) (2*β*h) := by
  rw [horiz_smul,gapOp,fieldOp,map_sub,map_sub,horiz_smul,horiz_smul,horiz_H,map_one,
    offset,basis_smul]
  linear_combination (norm := module) diag_split h β L

theorem stable_offset (ht : 0 ≤ t) (hk : |K| ≤ 2*t) (hb : 0 ≤ β) (s : ℝ) (hs : 0 ≤ s) :
    Stable (exp (s • offset t K μ h E β L)) := by
  have hx := field_gen ht hk μ 0 (mul_nonneg hs hb) L
  simp only [fieldOp,Complex.ofReal_zero,zero_smul,sub_zero,Complex.ofReal_mul,basis_smul,
    ← mul_neg,mul_smul] at hx
  rw [offset,smul_add,← Complex.coe_smul,← Complex.coe_smul s,basis_smul,smul_smul (s:ℂ) ((β:ℂ)*_)]
  exact (hx.add (scalar_gen _)).exp

theorem field_decay (P Q : Op (Site L)) (i j : Config (Site L))
    (ht : 0 ≤ t) (hk : |K| ≤ 2*t) (hh : 0 ≤ h) (μ E : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ β : ℝ, 0 ≤ β →
      let A := horiz (exp ((-(β:ℂ)) • gapOp t K μ h E L))
      ‖cross P Q i j A‖ ≤ Real.exp (-(2*β*h)) * (C * ‖corner A‖^2) := by
  obtain ⟨C,hc,hb⟩ := decay_bound P Q i j
  refine ⟨C,hc,?_⟩
  intro β hβ
  dsimp only
  rw [horiz_exp,decompose]
  exact hb _ (stable_offset ht hk hβ) _ (by positivity)

end XY.Square.Disk
