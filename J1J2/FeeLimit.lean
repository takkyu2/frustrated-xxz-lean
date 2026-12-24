module

public import J1J2.Epoch

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace TorusFee

variable {L n : ℕ} {x y r g K : ℝ} {p : Site L} {ω : State}

open Sharp

variable {W D : ℝ → ℝ → ℝ} {b C t P : ℝ} {f : Cell → ℝ} {F : Finset Cell}

/-- Taking the observation window to infinity at fixed cutoff degree n yields the infrared energy bound. -/
theorem at_cutoff (n : ℕ) {l : ℕ → ℕ} (hl : Tendsto l atTop atTop)
    (hW : Weight W) (hd : Price g b D)
    (hk : 0 ≤ K) (hg : 0 ≤ g) (hu : g < 1/2) (hr : 0 ≤ r)
    (hw : Minimizer (1/2) K g ω)
    (hR : Tendsto (read W (transverseKernel ω)) atTop (𝓝 t))
    (hI : Tendsto (fun i => integral n (l i) W D ω K g r) atTop (𝓝 P))
    (hc : 0 ≤ C)
    (hF : ∀ {j} (p : Site j), 1-Momentum.test F p ≤ C * (1-gamma p)) :
    4*r*(t - Gram.square (transverseKernel ω) F -
      C/((↑(2*n):ℝ)+1)*transverseKernel ω 0) ≤ P := by
  have he : Gram.IsKernel (transverseKernel ω) := kernel_pos false hw.1
  have ha : Tendsto (fun L => localAverage L (transverseKernel ω)) atTop
      (𝓝 (transverseKernel ω)) := localAverage_limit (kernel_le false hw.1)
  have hv : Continuous (fun f => Gram.square f F) := by
    unfold Gram.square Gram.cross
    fun_prop
  have hz : Tendsto (error ω K g) atTop (𝓝 0) := uncertainty_limit hw.1 K g
  have hU := hI.add ((hz.comp hl).const_mul (loss n r b))
  rw [mul_zero,add_zero] at hU
  apply le_of_tendsto_of_tendsto _ hU
  · exact Eventually.of_forall fun i => (mul_le_mul_of_nonneg_left
      (retained_lower n (l i) (kernel_even he) (kernel_positive he) hW hc hF)
      (by positivity : 0 ≤ 4*r)).trans (integrated n (l i) hW hd hk hg hu hr hw)
  exact (((hR.sub (hv.continuousAt.tendsto.comp ha)).sub
    ((tendsto_pi_nhds.mp ha 0).const_mul (C/((↑(2*n):ℝ)+1)))).const_mul (4*r)).comp hl

/-- A uniform majorant for all sufficiently late cutoffs is enough. -/
def Pays (W D : ℝ → ℝ → ℝ) (ω : State) (K g r P : ℝ) :=
  ∀ᶠ n in atTop, ∃ (l : ℕ → ℕ) (a : ℝ), Tendsto l atTop atTop ∧
    Tendsto (fun i => integral n (l i) W D ω K g r) atTop (𝓝 a) ∧ a ≤ P

theorem Pays.order (h : Pays W D ω K g r P)
    (hW : Weight W) (hd : Price g b D)
    (hk : 0 ≤ K) (hg : 0 ≤ g) (hu : g < 1/2) (hr : 0 < r)
    (hw : Minimizer (1/2) K g ω)
    (hR : Tendsto (read W (transverseKernel ω)) atTop (𝓝 t)) :
    t - P/(4*r) ≤ bx ω := by
  apply Gram.weight_bound
  intro F hF
  obtain ⟨C,hc,hs⟩ := window_control hF
  have hn : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (f:=id) (fun n => by simp only [id]; omega) tendsto_id
  have hz : Tendsto (fun n : ℕ => C/((↑(2*n):ℝ)+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun n => le_add_of_nonneg_right zero_le_one) (tendsto_natCast_atTop_atTop.comp hn))
  have hp : 4*r*(t - Gram.square (transverseKernel ω) F -
      0*transverseKernel ω 0) ≤ P := by
    refine le_of_tendsto ((tendsto_const_nhds.sub
      (hz.mul_const (transverseKernel ω 0))).const_mul (4*r)) ?_
    filter_upwards [h] with n hn'
    obtain ⟨l,a,hl,hi,hp⟩ := hn'
    exact (at_cutoff n hl hW hd hk hg hu hr.le hw hR hi hc hs).trans hp
  change t - P/(4*r) ≤ Gram.square (transverseKernel ω) F
  rw [sub_le_comm,le_div_iff₀ (by positivity)]
  linarith only [hp]

end TorusFee
end FrustratedXXZ
