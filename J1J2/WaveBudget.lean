module

public import J1J2.WaveResponse

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

variable {L n : ℕ} {t K g r A B : ℝ} {ω : State} {p : Site L}

def oscillator (ω : State) (K g : ℝ) (p : Site L) :=
  (band ω (1/2) K step p + g*band ω (-(1/2)) K diagStep p) / (4*(1-2*g))

def leakage (ω : State) (K g : ℝ) (L : ℕ) :=
  (leak (waveCost ω (1/2) K ∘ step) step L +
   g*leak (waveCost ω (-(1/2)) K ∘ diagStep) diagStep L) / (4*(1-2*g)) +
  leak (fun _ => -1) step L / 4

theorem leakage_limit (ω K g) : Tendsto (leakage ω K g) atTop (𝓝 0) := by
  have h := (((leak_limit (waveCost ω (1/2) K ∘ step) step).add
    ((leak_limit (waveCost ω (-(1/2)) K ∘ diagStep) diagStep).const_mul g)).div_const (4*(1-2*g))).add
    ((leak_limit (fun _ => -1) step).div_const 4)
  unfold leakage
  simpa only [mul_zero,add_zero,zero_div] using h

theorem leakage_nonneg (ω : State) (K : ℝ) (hg : 0 ≤ g) (hu : g < 1/2) (L) :
    0 ≤ leakage ω K g L := by
  unfold leakage
  exact add_nonneg (div_nonneg (add_nonneg (leak_nonneg ..)
    (mul_nonneg hg (leak_nonneg ..))) (by linarith)) (div_nonneg (leak_nonneg ..) (by norm_num))

theorem upper_band (ω t K d) (p : Site L) :
    layerEnergy ω t K d p ≤ band ω t K d p + leak (waveCost ω t K ∘ d) d L :=
  edge_le d (baseCost ω t K ∘ d) (waveCost ω t K ∘ d) p

theorem window_budget (hk : 0 ≤ K) (hg : 0 ≤ g) (hu : g < 1/2)
    (hw : Minimizer (1/2) K g ω) (p : Site L) (r : ℝ) :
    4*r*fejer (laplace (transverseKernel ω)) p ≤
      oscillator ω K g p + leakage ω K g L + r^2*(1-gamma p+leakage ω K g L) := by
  have hl : 0 < 1-2*g := by linarith
  have hh := wave_response hk hg hu.le hw p r
  have hd := gradient_le p
  have he := upper_band ω (1/2) K step p
  have hf := upper_band ω (-(1/2)) K diagStep p
  have hi := add_nonneg (leak_nonneg (waveCost ω (1/2) K ∘ step) step L)
    (mul_nonneg hg (leak_nonneg (waveCost ω (-(1/2)) K ∘ diagStep) diagStep L))
  have hj := leak_nonneg (fun _ => -1) step L
  unfold oscillator leakage
  apply le_of_mul_le_mul_right _ (show 0 < 4*(1-2*g) by positivity)
  rw [add_mul, add_mul, div_mul_cancel₀ _ (by positivity),
    add_mul,div_mul_cancel₀ _ (by positivity),mul_assoc (r^2),add_mul,
    add_mul,div_mul_cancel₀ _ (by positivity)]
  linarith only [hh,he,mul_le_mul_of_nonneg_left hf hg,
    mul_le_mul_of_nonneg_left hd (mul_nonneg hl.le (sq_nonneg r)),
    mul_nonneg hl.le hj,mul_nonneg (sq_nonneg r) hi]

theorem momentum_budget (hk : 0 ≤ K) (hg : 0 ≤ g) (hu : g < 1/2)
    (hw : Minimizer (1/2) K g ω)
    (hm : ∀ L n, (∑ p : Site L, oscillator ω K g p * Momentum.charge 1 n (gamma p))/volume L ≤
      A*avg L (Momentum.charge 1 n) + B*avg L (Momentum.charge 2 n)) :
    Budget (transverseKernel ω) A B :=
  ⟨leakage ω K g,leakage_limit ..,fun L => ⟨leakage_nonneg ω K hg hu L,
    oscillator ω K g,window_budget hk hg hu hw,hm L⟩⟩

end FrustratedXXZ
