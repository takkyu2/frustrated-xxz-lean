module

public import J1J2.FeeLimit

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace TorusFee

open Sharp

variable {L : ℕ} {ω : State} {K g b a d f x y w t R : ℝ} {U V W D : ℝ → ℝ → ℝ}

/-- Mode-dependent signed multiplier bound that remains valid even when the leading coefficient vanishes. -/
theorem tilt (ha : 0 ≤ a) (hd : 0 ≤ d) (he : a ≤ R) (hf : d ≤ R)
    (hw : w^2 ≤ a*d) :
    ∃ r : ℝ, 0 ≤ r ∧ w ≤ a*r ∧ a*r ≤ R ∧ a*r^2 ≤ d := by
  rcases le_total w 0 with hn|hn
  · refine ⟨0, le_rfl, ?_, ?_, ?_⟩ <;> simp [hn,ha.trans he,hd]
  rcases ha.eq_or_lt with h|h
  · subst a
    have hz : w = 0 := by nlinarith
    refine ⟨0,le_rfl,?_,?_,?_⟩ <;> simp [hz,he,hd]
  have hr : w ≤ R := by nlinarith only [hw, mul_le_mul he hf hd (ha.trans he),hn,ha.trans he]
  have hv : a*(w/a) = w := mul_div_cancel₀ _ h.ne'
  refine ⟨w/a,by positivity,hv.ge,hv.le.trans hr,?_⟩
  rw [sq,← mul_assoc,hv,← mul_div_assoc, div_le_iff₀ h,← sq, mul_comm d]
  exact hw

theorem tilted_loss (n : ℕ) (he : a ≤ R) (hb : 0 ≤ b)
    {r : ℝ} (hr : a*r ≤ R) (hd : a*r^2 ≤ R) :
    a*loss n r b ≤ R*loss n 1 b := by
  have h : 0 ≤ cap n := by unfold cap; positivity
  unfold loss slack
  linear_combination cap n*he + (4*(cap n)^2*b)*hr + ((cap n)^3*b^2)*hd

structure Pairing (U V W : ℝ → ℝ → ℝ) (R : ℝ) : Prop where
  left : ∀ {L} (p : Site L), 0 ≤ U (gamma p) (nu p) ∧ U (gamma p) (nu p) ≤ R
  right : ∀ {L} (p : Site L), 0 ≤ V (gamma p) (nu p) ∧ V (gamma p) (nu p) ≤ R
  det : ∀ {L} (p : Site L), (W (gamma p) (nu p))^2 ≤ U (gamma p) (nu p)*V (gamma p) (nu p)

def fee (U V D : ℝ → ℝ → ℝ) (ω : State) (K g x y : ℝ) :=
  U x y * radial ω K g x y + V x y * D x y

theorem Pairing.mode (h : Pairing U V W R) (hd : Price g b D)
    (hk : 0 ≤ K) (hg : 0 ≤ g) (hu : g < 1/2) (hw : Minimizer (1/2) K g ω)
    (p : Site L) (n : ℕ) :
    4 * ((W (gamma p) (nu p)*retain n (gamma p))*intensity (transverseKernel ω) p) ≤
    poly (2*n) (gamma p) * fee U V D ω K g (gamma p) (nu p) +
      R*loss n 1 b * uncertainty ω K g p := by
  obtain ⟨ha,he⟩ := h.left p
  obtain ⟨ha',he'⟩ := h.right p
  obtain ⟨r,hr,ht,hc,hv⟩ := tilt ha ha' he he' (h.det p)
  have hp : 0 < poly (2*n) (gamma p) := by linarith only [lower (gamma_lo p) n]
  have ht' := retain_pos n (gamma_hi p)
  have hh : 0 ≤ intensity (transverseKernel ω) p := intensity_nonneg (kernel_positive (kernel_pos false hw.1)) p
  have hq := (hd p).1
  have hl := tilted_loss n he (hq.trans (hd p).2.1) hc (hv.trans he')
  have hs := uncertainty_nonneg ω K hg p
  unfold fee
  linear_combination (4*retain n (gamma p)*intensity (transverseKernel ω) p)*ht +
    U (gamma p) (nu p)*(charged hd hk hg hu hr hw p n) +
    (poly (2*n) (gamma p)*D (gamma p) (nu p))*hv + uncertainty ω K g p*hl

end TorusFee
end FrustratedXXZ
