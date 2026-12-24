module

public import XXZ.TwoLine
public import XXZ.RootLog

/-!
# A product bound for centered insertions of arbitrary multiplicity
-/

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace XY.Square.Upper

open Complex Polynomial

variable {k n : ℕ} {s η : ℝ} {F : ℂ → ℂ → ℂ}

def front (F : ℂ → ℂ → ℂ) (s : ℝ) :=
  -s * (dx F (point s) (point s) / F (point s) (point s)).im

theorem Pair.front_nonneg (h : Pair k n F) (hs : 0 < s) : 0 ≤ front F s := by
  have hi : 0 < (point s).im := by rwa [point_im]
  have he := (h.left (point s)).anti (fun x hx => h.regular _ _ hx hi) hi.le (h.regular _ _ hi hi)
  exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hs.le) he

theorem Pair.front_ge (h : Pair k n F) (he : F 1 0 = 0) (hs : 0 < s) :
    1 - s * Pair.cost k (point s) * ‖Pair.cross F 0‖ ≤ front F s := by
  have hi : 0 < (point s).im := by rwa [point_im]
  obtain ⟨p,q,d,r⟩ := h.frame hi
  have h₁ := r.pf.drop ((r.pe 1).trans he) hs
  rw [r.slope_p] at h₁
  have h₂ := (le_abs_self _).trans ((abs_im_le_norm _).trans (h.comparison hi))
  rw [sub_im] at h₂
  have hh : s * (1/s) = 1 := by field_simp
  unfold front
  linarith only [hh,mul_le_mul_of_nonneg_left h₁ hs.le,mul_le_mul_of_nonneg_left h₂ hs.le]

def factor (k : ℕ) (η : ℝ) :=
  Real.sqrt (2 * η^2 * Pair.cost k (point (η^2)))

theorem factor_pos (k : ℕ) (hη : 0 < η) : 0 < factor k η :=
  Real.sqrt_pos.mpr (mul_pos (by positivity) (Pair.cost_pos ..))

theorem Pair.suppress (h : Pair k n F) (he : F 1 0 = 0) (hη : 0 < η) (hu : η ≤ 1) :
    Real.exp (Real.log (η^2) * front F (η^2)) ≤
    η + factor k η * Real.sqrt ‖Pair.cross F 0‖ := by
  have hs : 0 < η^2 := by positivity
  have hl := Real.log_nonpos hs.le (show η^2 ≤ 1 by nlinarith)
  have hc := Pair.cost_pos k (point (η^2))
  by_cases hf : 1/2 ≤ front F (η^2)
  · refine le_trans ?_ (le_add_of_nonneg_right
      (mul_nonneg (factor_pos k hη).le (Real.sqrt_nonneg _)))
    refine le_trans ?_ (Real.exp_log hη).le
    rw [Real.exp_le_exp]
    have hh := mul_le_mul_of_nonpos_left hf hl
    rw [Real.log_pow] at hh ⊢
    norm_num at hh ⊢
    linarith only [hh]
  have hh := h.front_ge he hs
  refine (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg hl (h.front_nonneg hs))).trans ?_
  refine le_trans ?_ (le_add_of_nonneg_left hη.le)
  rw [factor,← Real.sqrt_mul (by positivity),Real.one_le_sqrt]
  linarith only [hf,hh]

/-- One two-variable section per insertion. Only the first degree enters the constant. -/
theorem many {ι : Type} (s : Finset ι) (G : ℂ → ℂ) (F : ι → ℂ → ℂ → ℂ)
    {d : ℕ} (hd : Deg d G) (hg : ∀ z : ℂ, 0 < z.im → G z ≠ 0)
    (h : ∀ i ∈ s, Pair k n (F i)) (he : ∀ i ∈ s, F i 1 0 = 0)
    (hdiag : ∀ i ∈ s, ∀ z, F i z z = G z)
    (hsum : ∀ z, deriv G z = ∑ i ∈ s, dx (F i) z z)
    (hη : 0 < η) (hu : η ≤ 1) :
    ‖G 1‖ ≤ (∏ i ∈ s, (η + factor k η * Real.sqrt ‖Pair.cross (F i) 0‖)) *
      ‖G (point 1)‖ := by
  obtain ⟨p,_,hp⟩ := hd
  have hf : Free p := fun z hz => (hp _).trans_ne (hg z hz)
  have hh (z) : slope p z = deriv G z / G z := by
    rw [slope,hp,← (p.hasDerivAt z).deriv,funext hp]
  have hs : 0 < η^2 := by positivity
  have hb := hf.growth hs (by nlinarith)
  rw [hp,hp,hh,hsum] at hb
  have hw : -(η^2) * ((∑ i ∈ s, dx (F i) (point (η^2)) (point (η^2))) / G (point (η^2))).im =
      ∑ i ∈ s, front (F i) (η^2) := by
    rw [Finset.sum_div,Complex.im_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => by rw [front,hdiag i hi]
  rw [hw,Finset.mul_sum,Real.exp_sum] at hb
  refine hb.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
    fun i hi => (h i hi).suppress (he i hi) hη hu

end XY.Square.Upper
