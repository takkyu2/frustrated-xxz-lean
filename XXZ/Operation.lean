module

public import XXZ.Gaussian
public import XXZ.Wrap

/-!
# A local measurement with an exact polynomial normalization
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Instrument


open Matrix
open scoped MatrixOrder ComplexOrder

variable {X : Type} [Fintype X]

def Lower (A : Op X) : Prop := ∀ ψ, 0 ≤ (ev ψ A).re

theorem Lower.sample {A : Op X} (ha : Lower A) {m : Table X} (h : m ∈ ensembles X) :
    0 ≤ (moment m A).re := by
  obtain ⟨ψ,rfl⟩ := ensemble_family h
  rw [moment_family,Complex.re_sum]
  exact Finset.sum_nonneg fun i _ => ha _

theorem Lower.normalize {A : Op X} (ha : ∀ ψ, mass ψ = 1 → 0 ≤ (ev ψ A).re) :
    Lower A := by
  intro ψ
  obtain ⟨φ,hm,hφ⟩ := pure_normalize ψ
  have he : ev ψ A = (mass ψ : ℂ) * ev φ A := by
    rw [← moment_pure,hφ,← moment_pure]
    simp only [moment,Pi.smul_apply,Complex.real_smul,Finset.mul_sum]
    simp only [mul_left_comm (mass ψ : ℂ)]
  rw [he,Complex.re_ofReal_mul]
  exact mul_nonneg (mass_nonneg _) (ha _ hm)

theorem complete (B : Op X) :
    ∃ (C : Op X) (c : ℝ), 0 ≤ c ∧ Cᴴ*C = (c:ℂ) • (1 : Op X) - (Bᴴ*B)*(Bᴴ*B) := by
  let G := Bᴴ*B
  have hg : Gᴴ = G := by simp [G]
  obtain ⟨ψ,hψ,hc⟩ := (unit_compact X).exists_isMaxOn (unit_nonempty X)
    (Complex.continuous_re.comp (continuous_ev (G*G))).continuousOn
  let c := max (ev ψ (G*G)).re 0
  let E : Op X := (c:ℂ) • (1 : Op X) - G*G
  have he : E.PosSemidef := by
    apply ev_real_le_posSemidef
    · simp [Matrix.IsHermitian,E,hg]
    apply Lower.normalize
    intro φ hφ
    unfold E
    rw [ev_sub,ev_smul,ev_one,hφ,Complex.sub_re,
      Complex.re_ofReal_mul,Complex.ofReal_re,mul_one]
    exact sub_nonneg.mpr ((hc hφ).trans (le_max_left _ _))
  refine ⟨CFC.sqrt E,c,le_max_right _ _,?_⟩
  rw [(nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg E)).isHermitian.eq,
    CFC.sqrt_mul_sqrt_self _ he.nonneg]

def dissipate (H B F : Op X) : Op X :=
  Bᴴ*((H+F)*B-B*H) + (Bᴴ*(H+F)-H*Bᴴ)*B

def remainder (H B C : Op X) : Op X :=
  let G := Bᴴ*B
  G*(H*G-G*H) + Cᴴ*(H*C-C*H)

def scale (r c : ℝ) : ℝ := 1+r^2*c

def adjust (H B C F : Op X) (r c : ℝ) : Op X :=
  ((scale r c : ℂ)⁻¹) • ((r:ℂ) • dissipate H B F + ((r:ℂ)^2) • remainder H B C)

variable {H B C F : Op X} {c r : ℝ}

theorem expand (H F : Op X) (r : ℝ)
    (hc : Cᴴ*C = (c:ℂ) • (1 : Op X) - (Bᴴ*B)*(Bᴴ*B)) :
    let U := 1 - (r:ℂ) • (Bᴴ*B)
    Uᴴ * H * U + (r:ℂ) • (Bᴴ * (H+F) * B + Bᴴ * (H+F) * B) + ((r:ℂ)^2) • (Cᴴ*H*C) =
      (scale r c : ℂ) • H + ((r:ℂ) • dissipate H B F + ((r:ℂ)^2) • remainder H B C) := by
  have he : Cᴴ*(C*H) = (c:ℂ) • H - Bᴴ*(B*(Bᴴ*(B*H))) := by
    rw [← Matrix.mul_assoc,hc,sub_mul,smul_mul,one_mul]
    simp [Matrix.mul_assoc]
  simp only [scale,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_one,Complex.ofReal_pow,
    dissipate,remainder,conjTranspose_sub,conjTranspose_smul,conjTranspose_one,conjTranspose_mul,
    conjTranspose_conjTranspose,Complex.star_def,Complex.conj_ofReal,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.add_mul,Matrix.mul_add,Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.mul_one,
    Matrix.mul_assoc,he]
  module

theorem apply_one (ha : Lower H) (hb : Lower (H+F)) (h : 0 ≤ c) (hr : 0 < r)
    (hc : Cᴴ*C = (c:ℂ) • (1 : Op X) - (Bᴴ*B)*(Bᴴ*B)) :
    Lower (H + adjust H B C F r c) := by
  have hp : 0 < scale r c := by unfold scale; positivity
  intro ψ
  apply nonneg_of_mul_nonneg_right _ hp
  rw [← Complex.re_ofReal_mul,← ev_smul,smul_add,adjust,
    smul_inv_smul₀ (by exact_mod_cast hp.ne'),← expand _ _ _ hc]
  simp only [ev_add,ev_smul,← ev_post,Complex.add_re,← Complex.ofReal_pow,Complex.re_ofReal_mul]
  simp only [Lower,ev_add,Complex.add_re] at hb
  exact add_nonneg (add_nonneg (ha _) (mul_nonneg hr.le (add_nonneg (hb _) (hb _))))
    (mul_nonneg (sq_nonneg _) (ha _))

end XY.Square.Instrument
