module

public import J1J2.Dispersion
public import J1J2.Correlations

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Sharp

variable {L : ℕ} {f : Cell → ℝ} {x : Cell} {p : Site L} {K g ε r : ℝ} {ω : State}

def swap (L : ℕ) : Equiv.Perm (Site L) := Equiv.prodComm _ _

theorem gamma_swap (p : Site L) : gamma (swap L p) = gamma p := by
  simp [swap,gamma,cosP,tone_axis,component,add_comm]

theorem nu_swap (p : Site L) : nu (swap L p) = nu p := by
  simp [swap,nu,cosP,tone_axis,component,mul_comm]

theorem cos_rev (p : Site L) (a : Bool) : cosP (reverseY L p) a = cosP p a := by
  cases a
  · simp [cosP,tone_axis,component,reverseY]
  have hb : tone (reverseY L p) (project L (step true)) =
      conj (tone p (project L (step true))) := by
    rw [← neg_tone]
    simp [tone_axis,component,reverseY]
  rw [cosP,hb,Complex.conj_re]
  rfl

theorem gamma_rev (p : Site L) : gamma (reverseY L p) = gamma p := by
  simp only [gamma,cos_rev]

theorem nu_rev (p : Site L) : nu (reverseY L p) = nu p := by
  simp only [nu,cos_rev]

def average (F : Site L → ℝ) (p : Site L) :=
  (F p + F (reverseY L p) + F (swap L p) + F (reverseY L (swap L p)))/4

theorem average_nonneg {F : Site L → ℝ} (h : ∀ p, 0 ≤ F p) (p : Site L) :
    0 ≤ average F p := by
  unfold average
  exact div_nonneg (add_nonneg (add_nonneg (add_nonneg (h _) (h _)) (h _)) (h _)) (by norm_num)

theorem average_sum (F : Site L → ℝ) :
    ∑ p, average F p = ∑ p, F p := by
  simp only [average,← sum_div,sum_add_distrib]
  rw [Equiv.sum_comp (reverseY L) F,Equiv.sum_comp (swap L) F,
    Equiv.sum_comp (swap L) (fun p => F (reverseY L p)),Equiv.sum_comp (reverseY L) F]
  ring

theorem weighted_sum (F : Site L → ℝ) (w : ℝ → ℝ → ℝ) :
    ∑ p, w (gamma p) (nu p) * average F p = ∑ p, w (gamma p) (nu p) * F p := by
  rw [← average_sum (fun p => w (gamma p) (nu p) * F p)]
  refine sum_congr rfl fun p _ => ?_
  simp only [average,gamma_rev,gamma_swap,nu_rev,nu_swap]
  ring

theorem tone_pair (p : Site L) (a : Bool) :
    average (fun q => toneCos q (step a)) p = gamma p := by
  change average (fun q => cosP q a) p = _
  simp only [average,cos_rev]
  cases a <;> simp [swap,gamma,cosP,tone_axis,component] <;> ring

theorem reverse_diag (p : Site L) (a : Bool) :
    toneCos (reverseY L p) (diagStep a) = toneCos p (diagStep (!a)) := by
  cases a <;> simp [toneCos,tone,project,diagStep,step,reverseY]

theorem tone_pair_diag (p : Site L) (a : Bool) :
    average (fun q => toneCos q (diagStep a)) p = nu p := by
  simp only [average,reverse_diag]
  have he := diag_cos (swap L p)
  rw [nu_swap] at he
  cases a <;> simp only [Bool.not_false,Bool.not_true] <;> linarith only [he,diag_cos p]

theorem averaged_band (ω : State) (t K : ℝ) (d : Bool → Cell)
    (p : Site L) (v : ℝ) (h : ∀ a, average (fun q => toneCos q (d a)) p = v) :
    average (band ω t K d) p = 4*shell ω t K d v := by
  simp only [average,band,Fintype.sum_bool,shell,axialMean]
  have h1 := h false
  have h2 := h true
  unfold average at h1 h2
  linear_combination (2*waveCost ω t K (d false))*h1 + (2*waveCost ω t K (d true))*h2

theorem average_moment (ω : State) (K g : ℝ) (p : Site L) :
    average (momentCost ω K g) p = radial ω K g (gamma p) (nu p) := by
  have h1 := averaged_band ω (1/2) K step p _ (tone_pair p)
  have h2 := averaged_band ω (-(1/2)) K diagStep p _ (tone_pair_diag p)
  unfold average at h1 h2 ⊢
  unfold momentCost radial
  linear_combination h1/4 + g*h2/4

def intensity (f : Cell → ℝ) (p : Site L) := average (fejer f) p

def uncertainty (ω : State) (K g : ℝ) (p : Site L) :=
  remainder ω K g L + average (seamError (transverseKernel ω) g) p

theorem uncertainty_nonneg (ω : State) (K : ℝ) (hg : 0 ≤ g) (p : Site L) :
    0 ≤ uncertainty ω K g p :=
  add_nonneg (remainder_nonneg ω K hg L) (average_nonneg (seamError_nonneg _ hg) p)

theorem sym_window (hk : 0 ≤ K) (hg : 0 ≤ g) (hu : g < 1/2)
    (hw : Minimizer (1/2) K g ω) (p : Site L) (hr : 0 ≤ r) :
    4*r*stiffness g (gamma p) (nu p)*intensity (transverseKernel ω) p ≤
      radial ω K g (gamma p) (nu p) + r^2*stiffness g (gamma p) (nu p) +
      (1+4*r+r^2)*uncertainty ω K g p := by
  have he (q : Site L) := window hk hg hu hw q hr
  have hs := add_le_add (add_le_add (he p) (he (reverseY L p)))
    (add_le_add (he (swap L p)) (he (reverseY L (swap L p))))
  simp only [gamma_swap,gamma_rev,nu_swap,nu_rev] at hs
  rw [← average_moment]
  have ha := average_nonneg (seamError_nonneg (transverseKernel ω) hg) p
  unfold uncertainty intensity
  unfold average at ha ⊢
  linarith only [hs,ha,mul_nonneg (sq_nonneg r) ha,
    mul_nonneg hr (remainder_nonneg ω K hg L)]

theorem intensity_nonneg (h : Positive f) (p : Site L) :
    0 ≤ intensity f p := average_nonneg (fejer_pos h) p

theorem uncertainty_limit (hw : TI ω) (K g : ℝ) :
    Tendsto (fun L => (∑ p : Site L, uncertainty ω K g p)/volume L) atTop (𝓝 0) := by
  have he : Gram.IsKernel (transverseKernel ω) := kernel_pos false hw
  have ht := (remainder_limit ω K g).add
    (seamError_limit (kernel_positive he) (kernel_even he) (kernel_le false hw) g)
  rw [zero_add] at ht
  refine ht.congr fun L => ?_
  simp only [uncertainty,sum_add_distrib,average_sum,add_div,sum_const,card_univ,nsmul_eq_mul]
  rw [show (Fintype.card (Site L) : ℝ) = volume L from rfl,mul_div_cancel_left₀ _ (volume_pos L).ne']

end Sharp
end FrustratedXXZ
