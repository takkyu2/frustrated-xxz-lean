module

public import XXZ.Reach

/-!
# Zeroth and first derivative tests at fixed volume
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator

variable {X : Type} [Fintype X] {M D Q : ℂ → Op X} {P a δ : ℝ}

def Cap (A : Op X) (a : ℝ) := ∀ ψ, val ψ A ≤ a*mass ψ

def Earn (A : Op X) (a : ℝ) := ∃ ψ, mass ψ = 1 ∧ a ≤ val ψ A

namespace Frame

variable {f : Frame X} {s : ℝ}

theorem upper (h : f.Valid) (hu : Cap (f.target s) a)
    (hh : ‖f.tail s‖ ≤ δ) : Cap (herm (f.matrix s)) (a+δ) := by
  intro ψ
  rw [main_part f h,val_add,add_mul]
  exact add_le_add (hu ψ) ((val_norm _ _).trans (mul_le_mul_of_nonneg_right
    ((herm_bound _).trans hh) (mass_nonneg _)))

theorem lower (h : f.Valid) (hl : Earn (f.target s) a)
    (hh : ‖f.tail s‖ ≤ δ) : Earn (herm (f.matrix s)) (a-δ) := by
  obtain ⟨ψ,hψ,ha⟩ := hl
  refine ⟨ψ,hψ,?_⟩
  have ht := val_norm ψ (-herm (f.tail s))
  rw [show -herm (f.tail s) = (-1:ℝ) • herm (f.tail s) by simp,val_scale,
    norm_smul,hψ,mul_one,Real.norm_eq_abs,abs_neg,abs_one,one_mul] at ht
  rw [main_part f h,val_add]
  linarith [(herm_bound _).trans hh]

theorem tangent (h : f.Valid) (hu : Cap (f.target s + s^2 • f.correction) a)
    (hh : ‖f.rest s‖ ≤ δ) : Cap (drift (f.matrix s)) (a+δ) := by
  intro ψ
  have hb := (val_norm ψ _).trans (mul_le_mul_of_nonneg_right hh (mass_nonneg ψ))
  have hu' := hu (exp (-f.skewPart s) *ᵥ ψ)
  have he : (exp (-f.skewPart s))ᴴ = exp (f.skewPart s) := by
    rw [← exp_conjTranspose,conjTranspose_neg,f.skew_adjoint h,neg_neg]
  have hg : mass (exp (-f.skewPart s) *ᵥ ψ) = mass ψ := by
    rw [← val_square,he,cancel_exp,val_one]
  rw [hg,← val_post,he] at hu'
  rw [rest,val_sub] at hb
  linarith

theorem uniform (d : ℕ) (ha : 0 ≤ a) (hd : 0 < δ) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ (L : ℕ) (f : Frame (Site L)), f.Bounded d a →
      ‖f.tail s‖ ≤ δ*(s^2 * volume L) ∧
      (f.Valid → ‖f.rest s‖ ≤ δ*(s^2 * volume L)) := by
  obtain ⟨C,_,h⟩ := error d ha
  obtain ⟨D,_,k⟩ := velocity d ha
  have ht (c : ℝ) : ∀ᶠ s in 𝓝[>] (0:ℝ), c*s ≤ δ :=
    ((show Tendsto (fun s : ℝ => c*s) (𝓝[>] 0) (𝓝 0) by
      simpa using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from nhdsWithin_le_nhds).const_mul c).eventually (gt_mem_nhds hd)).mono
          (fun _ h => le_of_lt h)
  filter_upwards [h,k,ht C,ht D] with s h₁ h₂ hc hd L f hf
  have hb (c : ℝ) (hc : c*s ≤ δ) : c*s^3*volume L ≤ δ*(s^2*volume L) :=
    (show c*s^3*volume L = (c*s)*(s^2*volume L) by ring).le.trans
      (mul_le_mul_of_nonneg_right hc (mul_nonneg (sq_nonneg _) (volume_pos _).le))
  exact ⟨(h₁ L f hf).bound.trans (hb _ hc),fun hv => (h₂ L f hf hv).trans (hb _ hd)⟩

end Frame

end XY.Square.Pulse
