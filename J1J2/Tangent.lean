module

public import J1J2.Binomial

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace TorusFee

variable {L n : ℕ} {x y r g K : ℝ} {p : Site L} {ω : State}

open Sharp

variable {a b t h F S U d R m : ℝ}

/-- The test parameter is bounded at fixed cutoff even at a zero of h. -/
theorem parameter (hr : 0 ≤ r) (ht : 0 ≤ t) (ht' : t ≤ 1) (hh : 0 ≤ h)
    (hf : 0 < F) (hd : 0 ≤ d) (hc : t ≤ F^2*h*d) :
    ∃ s : ℝ, 0 ≤ s ∧ s ≤ r*F*d ∧ s*h*F = r*t ∧ s^2*h ≤ r^2*d := by
  rcases hh.eq_or_lt with h0|h0
  · subst h
    have ht0 : t = 0 := le_antisymm (by simpa using hc) ht
    exact ⟨0,le_rfl,by positivity,by simp [ht0],by simpa using mul_nonneg (sq_nonneg r) hd⟩
  have he := mul_pos h0 hf
  let s := r*t/(h*F)
  have hs : 0 ≤ s := by unfold s; positivity
  have hp : s ≤ r*F*d := by
    unfold s
    rw [div_le_iff₀ he]
    linear_combination r*hc
  have hv : s*h*F = r*t := by rw [mul_assoc]; exact div_mul_cancel₀ _ he.ne'
  refine ⟨s,hs,hp,hv,?_⟩
  apply le_of_mul_le_mul_right _ hf
  linear_combination s*hv + r*t*hp + r^2*F*d*ht'

def slack (R : ℝ) := 1+4*R+R^2

theorem approximate (hr : 0 ≤ r) (ht : 0 ≤ t) (ht' : t ≤ 1) (hh : 0 ≤ h)
    (hf : 0 < F) (hd : 0 ≤ d) (hc : t ≤ F^2*h*d) (hu : 0 ≤ U)
    (hb : r*F*d ≤ R) (hw : ∀ s, 0 ≤ s →
      4*s*h*S ≤ m + s^2*h + (1+4*s+s^2)*U) :
    4*r*t*S ≤ F*(m+r^2*d+slack R*U) := by
  obtain ⟨s,hs,hp,hv,he⟩ := parameter hr ht ht' hh hf hd hc
  have h1 := hp.trans hb
  have h2 : 1+4*s+s^2 ≤ slack R := by unfold slack; gcongr
  have h3 := (hw s hs).trans (add_le_add (add_le_add le_rfl he)
    (mul_le_mul_of_nonneg_right h2 hu))
  calc
    _ = F*(4*s*h*S) := by rw [mul_assoc 4 r t,← hv]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 hf.le

def cap (n : ℕ) : ℝ := ↑(2*n)+1
def loss (n : ℕ) (r b : ℝ) := cap n * slack (r*cap n*b)

theorem fixed_mode (n : ℕ) (hx : -1 ≤ x) (hy : x ≤ 1) (hr : 0 ≤ r)
    (hh : 0 ≤ h) (hd : 0 ≤ d) (hb : d ≤ b) (hc : 1-x ≤ h*d)
    (hu : 0 ≤ U) (hw : ∀ s, 0 ≤ s → 4*s*h*S ≤ m + s^2*h + (1+4*s+s^2)*U) :
    4*r*retain n x*S ≤ poly (2*n) x * (m+r^2*d) + loss n r b * U := by
  have hp : 0 < poly (2*n) x := by linarith only [lower hx n]
  have hf : poly (2*n) x ≤ cap n := poly_cap hx hy _
  have hcap := hp.trans_le hf
  have ht : retain n x ≤ poly (2*n) x^2*h*d := by
    exact (safe n hx hy).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hc (sq_nonneg _))
  have he := approximate hr (retain_pos n hy) (retain_upper n x) hh hp hd ht hu
    (show r*poly (2*n) x*d ≤ r*cap n*b by gcongr) hw
  refine he.trans ?_
  have h0 := hd.trans hb
  have hw' : 0 ≤ slack (r*cap n*b) := by unfold slack cap; positivity
  rw [mul_add,loss,mul_assoc (cap n)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hf (mul_nonneg hw' hu))

def Weight (W : ℝ → ℝ → ℝ) :=
  ∀ {L} (p : Site L), 0 ≤ W (gamma p) (nu p) ∧ W (gamma p) (nu p) ≤ 1

def Price (g b : ℝ) (D : ℝ → ℝ → ℝ) :=
  ∀ {L} (p : Site L), 0 ≤ D (gamma p) (nu p) ∧ D (gamma p) (nu p) ≤ b ∧
    1-gamma p ≤ stiffness g (gamma p) (nu p)*D (gamma p) (nu p)

theorem stiff_lower (hg : 0 ≤ g) (p : Site L) :
    (1-2*g)*(1-gamma p) ≤ stiffness g (gamma p) (nu p) := by
  unfold stiffness
  linarith only [mul_le_mul_of_nonneg_left (nu_bounds p).1 hg]

theorem price_flat (hg : 0 ≤ g) (hu : g < 1/2) :
    Price g (1/(1-2*g)) (fun _ _ => 1/(1-2*g)) := by
  intro L p
  have h : 0 < 1-2*g := by linarith
  refine ⟨by positivity, le_rfl,?_⟩
  rw [← mul_div_assoc,le_div_iff₀ h,mul_one,mul_comm]
  exact stiff_lower hg p

theorem charged {D : ℝ → ℝ → ℝ} (hh : Price g b D)
    (hk : 0 ≤ K) (hg : 0 ≤ g) (hu : g < 1/2) (hr : 0 ≤ r)
    (hw : Minimizer (1/2) K g ω) (p : Site L) (n : ℕ) :
    4*r*retain n (gamma p)*intensity (transverseKernel ω) p ≤
    poly (2*n) (gamma p) * (radial ω K g (gamma p) (nu p)+r^2*D (gamma p) (nu p)) +
      loss n r b * uncertainty ω K g p := by
  obtain ⟨ha,hb,hc⟩ := hh p
  have he := (mul_nonneg (by linarith : 0 ≤ 1-2*g)
    (sub_nonneg.mpr (gamma_hi p))).trans (stiff_lower hg p)
  exact fixed_mode n (gamma_lo p) (gamma_hi p) hr he ha hb hc
    (uncertainty_nonneg ω K hg p) fun _ hs => sym_window hk hg hu hw p hs

end TorusFee
end FrustratedXXZ
