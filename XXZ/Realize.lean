module

public import XXZ.CapValue

/-!
# Normalized static tests with a common leading eigenvalue subtracted
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Pulse

open Matrix Finset NormedSpace
open scoped Matrix.Norms.L2Operator


namespace Estimate

theorem enlarge {f g : ℝ → ℝ} {R M ε η : ℝ} {S : Finset ℝ}
    (h : Ray.Approx g R η S) (hr : R ≤ M) (hr' : ∀ x ∈ S, ‖x‖ ≤ M)
    (he : ∀ x : ℝ, ‖x‖ ≤ M → |g x - f x| ≤ ε) : Ray.Approx f R (η+ε) S := by
  obtain ⟨F,hd,hu,hl⟩ := h
  refine ⟨F,hd,fun z hz hzr => (hu _ hz hzr).trans (Real.exp_le_exp.mpr ?_),
    fun x hx hx' => le_trans (Real.exp_le_exp.mpr ?_) (hl x hx hx')⟩
  · linarith only [(abs_le.mp (he z.re ((Complex.abs_re_le_norm z).trans
      (hzr.trans hr)))).2]
  linarith only [(abs_le.mp (he x (hr' x hx))).1]

end Estimate

namespace Waveform

variable {X : Type} [Fintype X] {w : Waveform X}
  {s P a b R ε δ : ℝ} {z : ℂ} {S : Finset ℝ} {f : ℝ → ℝ}

def score (w : Waveform X) (s b x : ℝ) :=
  (crest (w.Objective s x) - crest w.G) / b

theorem score_cont (h : w.Smooth) (s b : ℝ) : Continuous (w.score s b) := by
  have hc : Continuous w.B := h.B.continuous
  unfold score
  simp only [Objective,Frame.target,Frame.col,atTime,nextTerm,herm]
  fun_prop

def Excess (w : Waveform X) (P s b δ : ℝ) (z : ℂ) :=
  ∀ t ∈ Set.Icc 0 P, crest (w.Objective s z + s^2 • (w.atTime z t).correction) ≤
    crest (w.Objective s z) + δ*b

theorem test (hb : 0 < b) (hd : 0 < δ)
    (ho : w.Objective s z = w.Objective s z.re)
    (he : w.Excess P s b δ z) :
    w.TestsAt P s z (crest w.G + b*w.score s b z.re) (δ*b) := by
  have hh : crest w.G + b*w.score s b z.re = crest (w.Objective s z) := by
    rw [score,← ho]; field_simp; ring
  rw [hh]
  obtain ⟨hc,ψ,hψ,h⟩ := crest_spec (w.Objective s z)
  refine ⟨fun φ => (hc φ).trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right (by positivity)) (mass_nonneg _)),⟨ψ,hψ,?_⟩,?_⟩
  · exact (sub_le_self _ (by positivity)).trans h
  exact fun t ht φ => ((crest_spec _).1 φ).trans
    (mul_le_mul_of_nonneg_right (he t ht) (mass_nonneg _))

def Regular (w : Waveform X) (P M s : ℝ) (d : ℕ) (C : ℝ) (Ω : Set ℂ := Ray.right) :=
  w.Smooth ∧ Endpoints (w.rotate s) P ∧ Schedule (fun z (u : ℝ) => w.drive s z u) P Ω ∧
    (∀ z, w.Objective s z = w.Objective s z.re) ∧
    ∀ z : ℂ, ‖z‖ ≤ M → ∀ r : ℂ, ‖r‖ ≤ P+1 → (w.atTime z r).Bounded d C

theorem produce (hp : 0 < P)
    (hd : 0 < δ) (ht : 8*δ*Real.exp P ≤ ε)
    {M C : ℝ} (hr : R ≤ M) (hr' : ∀ x ∈ S, ‖x‖ ≤ M) (d : ℕ) (hc : 0 ≤ C) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ (L : ℕ) (w : Waveform (Site L)),
      w.Regular P M s d C →
      (∀ z : ℂ, ‖z‖ ≤ M → w.Excess P s (s^2*volume L) δ z) →
      (∀ x : ℝ, ‖x‖ ≤ M → |w.score s (s^2*volume L) x - f x| ≤ ε) →
      Ray.Approx f R (2*ε) S := by
  filter_upwards [Frame.uniform d hc hd,self_mem_nhdsWithin] with s hs h₀ L w hw he hg
  change 0 < s at h₀
  have hb := mul_pos (pow_pos h₀ 2) (volume_pos L)
  obtain ⟨h,hen,ht',ho,hB⟩ := hw
  rw [two_mul]
  apply Estimate.enlarge _ hr hr' hg
  refine stationary hp h hen ht' (score_cont h _ _) hb (mul_pos hd hb)
    (by convert mul_le_mul_of_nonneg_right ht hb.le using 1; ring) hr hr' ?_
      (fun z hz => test hb hd (ho z) (he z hz))
  intro z hz
  refine ⟨fun r hr => (hs L _ (hB z hz r hr)).1,fun t ht => ?_⟩
  have hh : ‖(t:ℂ)‖ ≤ P+1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
    linarith [ht.2]
  exact (hs L _ (hB z hz _ hh)).2 (h.valid _ _)

end Waveform

end XY.Square.Pulse
