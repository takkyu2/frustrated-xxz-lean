module

public import XXZ.SpaceTime

/-!
# A volume-independent perturbation scale for centered diagonal observables
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Upper


open NormedSpace Finset

variable {X I : Type} [Fintype X] [Fintype I] [DecidableEq I]
  {k : ℕ} {N B m ε η δ : ℝ}

structure Budget (k : ℕ) (B m N ε δ : ℝ) : Prop where
  pos : 0 < δ
  size : 0 ≤ B
  slope : 0 ≤ m
  fit : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ 4*η*B*B ≤ ε ∧
    (factor k η / η)^2 * (m^2 * (N^2*4)) * (2*η*B*B) * δ ≤ 1/2

theorem budget (k : ℕ) {B m : ℝ} (hb : 0 ≤ B) (hm : 0 ≤ m) (N : ℝ) (hε : 0 < ε) :
    ∃ δ, Budget k B m N ε δ := by
  let η := min 1 (ε/(4*B^2+1))
  have hη : 0 < η := by unfold η; positivity
  have he := (le_div_iff₀ (show 0 < 4*B^2+1 by positivity)).mp (min_le_right 1 (ε/(4*B^2+1)))
  let C := (factor k η / η)^2 * (m^2 * (N^2*4)) * (2*η*B*B)
  have hc : 0 ≤ C := by unfold C; positivity
  refine ⟨1/(2*C+1),by positivity,hb,hm,η,hη,min_le_left ..,?_,?_⟩
  · change η * (4*B^2+1) ≤ ε at he
    linarith only [he,hη]
  · change C * (1/(2*C+1)) ≤ 1/2
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    linarith

variable {t K μ h E : ℝ} {L : ℕ} {φ : Wave (Site L)}
    {S : I → Finset (Site L)} {D : I → Op (Site L)} {A : I → ℂ → Op (Site L)}
    {w : I → ℂ}

theorem concentration (ht : 0 ≤ t) (hk : |K| ≤ 2*t) (hh : 0 < h)
    (hg : FieldGround t K μ h E L φ) (hδ : Budget k B m N ε δ)
    (hs : Sparse S N) (hc : ∀ i, Curve k B (A i) (D i)) (hl : ∀ i, SlopeSupport (S i) m (D i))
    (he : ∀ i, ev (modulus φ) (A i 1) = 0) (hw : ∀ i, ‖w i‖ ≤ B)
    {V : Op (Site L)} (ha : V.IsHermitian) (hv : ∀ v, (ev v V).re = (ev (modulus v) V).re)
    (hr : ∑ i, w i • A i 1 = V) (v : Wave (Site L)) :
    h*δ * (ev v V).re ≤ (ev v (gapOp t K μ h E L)).re +
      (h*δ * ε * Fintype.card I) * mass v := by
  obtain ⟨η,hη,hu,hd,hm⟩ := hδ.fit
  have hp := hδ.pos
  have hb := hδ.size
  let z : I → ℂ := fun i => ((h*δ:ℝ):ℂ) * w i
  have hz (i) : ‖z i‖ ≤ h*δ*B := by
    unfold z
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
    exact mul_le_mul_of_nonneg_left (hw _) (by positivity)
  have hf : (factor k η / η)^2 * (m^2 * (N^2 * 4/h)) * (2*η*B*(h*δ*B)) ≤ 1/2 := by
    convert hm using 1
    field_simp
  have hg' := hg.modulus ht hh.le
  have hx {β : ℝ} := exponential_moment (β := β) (source_law ht hk hh hg') (plain_modulus _)
    (fun a ha => source_flow ht hk hg' ha) hc he hb
    (source_grid ht hk hh hg' (plain_modulus _) hs hδ.slope hl)
    (by positivity) hη hu hz (by positivity) hf
  have hy : ∑ i, z i • A i 1 = ((h*δ:ℝ):ℂ) • V := by
    simp_rw [z,mul_smul,← Finset.smul_sum,hr]
  rw [show h*δ * (ev v V).re = (ev v (((h*δ:ℝ):ℂ) • V)).re by
    rw [ev_smul,Complex.re_ofReal_mul]]
  refine source_compare ht hh hg ?_ ?_ ?_ v
  · simp [Matrix.IsHermitian,ha.eq]
  · intro u
    rw [ev_smul,ev_smul,Complex.re_ofReal_mul,Complex.re_ofReal_mul,hv u]
  · intro β hβ
    rw [← hy]
    apply (hx hβ).trans
    rw [Real.exp_le_exp]
    apply mul_le_mul_of_nonneg_left _ hβ.le
    linarith only [mul_le_mul_of_nonneg_right hd
      (by positivity : 0 ≤ h*δ * (Fintype.card I:ℝ))]

end XY.Square.Upper
