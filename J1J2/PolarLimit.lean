module

public import J1J2.PolarCut
public import J1J2.MomentOrder

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace TorusFee

open Sharp

variable {L : ℕ} {ω : State} {K g b a d f x y w t R : ℝ} {U V W D : ℝ → ℝ → ℝ}

open Moment

variable {z A C P : ℝ} {F : Finset Cell} {B : ℝ → ℝ → ℝ}

def polarChargeAt (B : ℝ → ℝ → ℝ) (n L : ℕ) :=
  (∑ p : Site L, poly (2*n) (gamma p) * B (gamma p) (nu p)) / volume L

def Covers (B G : ℝ → ℝ → ℝ) : Prop :=
  ∀ {L} (p : Site L), G (gamma p) (nu p) ≤ B (gamma p) (nu p)

theorem Covers.bound (h : Covers B (fee U V D ω K g)) (n L : ℕ) :
    mixedIntegral n L U V D ω K g ≤ polarChargeAt B n L := by
  apply div_le_div_of_nonneg_right _ (volume_pos L).le
  exact sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (h p)
    (by linarith only [lower (gamma_lo p) n])

theorem Pairing.cut_bound (h : Pairing U V W R) (n : ℕ) {l : ℕ → ℕ} (hl : Tendsto l atTop atTop)
    (hW : Contact W z A) (hd : Price g b D)
    (hk : 0 ≤ K) (hg : 0 ≤ g) (hu : g < 1/2)
    (hw : Minimizer (1/2) K g ω)
    (hR : Tendsto (read W (transverseKernel ω)) atTop (𝓝 t))
    (hB : Covers B (fee U V D ω K g)) (hI : Tendsto (fun i => polarChargeAt B n (l i)) atTop (𝓝 P))
    (hc : 0 ≤ C)
    (hF : ∀ {j} (p : Site j), 1-Momentum.test F p ≤ C * (1-gamma p)) :
    4*(t - z*Gram.square (transverseKernel ω) F -
      (z*C+A)/((↑(2*n):ℝ)+1)*transverseKernel ω 0) ≤ P := by
  have he : Gram.IsKernel (transverseKernel ω) := kernel_pos false hw.1
  have ha : Tendsto (fun L => localAverage L (transverseKernel ω)) atTop
      (𝓝 (transverseKernel ω)) := localAverage_limit (kernel_le false hw.1)
  have hv : Continuous (fun f => Gram.square f F) := by
    unfold Gram.square Gram.cross
    fun_prop
  have hz : Tendsto (error ω K g) atTop (𝓝 0) := uncertainty_limit hw.1 K g
  have hU := hI.add ((hz.comp hl).const_mul (R*loss n 1 b))
  rw [mul_zero,add_zero] at hU
  apply le_of_tendsto_of_tendsto _ hU
  · exact Eventually.of_forall fun i => (mul_le_mul_of_nonneg_left
      (hW.lower n (l i) (kernel_even he) (kernel_positive he) hc hF)
      (by norm_num : (0:ℝ) ≤ 4)).trans ((h.integrate n (l i) hd hk hg hu hw).trans (add_le_add (hB.bound n (l i)) le_rfl))
  exact (((hR.sub ((hv.continuousAt.tendsto.comp ha).const_mul z)).sub
    ((tendsto_pi_nhds.mp ha 0).const_mul ((z*C+A)/((↑(2*n):ℝ)+1)))).const_mul 4).comp hl

theorem Pairing.covered (h : Pairing U V W R) (hW : Contact W z A) (hd : Price g b D)
    (hk : 0 ≤ K) (hg : 0 ≤ g) (hu : g < 1/2)
    (hw : Minimizer (1/2) K g ω)
    (hR : Tendsto (read W (transverseKernel ω)) atTop (𝓝 t))
    (hB : Covers B (fee U V D ω K g)) (hI : Sums (takeGrid B) P) :
    4*(t-z*bx ω) ≤ P := by
  obtain ⟨v,hv,ha⟩ := hI
  have hb (F : Finset Cell) (hF : F.Nonempty) :
      4*(t-z*Gram.square (transverseKernel ω) F) ≤ P := by
    obtain ⟨C,hc,hs⟩ := window_control hF
    have hn : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
      tendsto_atTop_mono (f:=id) (fun n => by simp only [id]; omega) tendsto_id
    have hz : Tendsto (fun n : ℕ => (z*C+A)/((↑(2*n):ℝ)+1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_atTop_mono
        (fun n => le_add_of_nonneg_right zero_le_one) (tendsto_natCast_atTop_atTop.comp hn))
    have hb := ((tendsto_const_nhds (x:=t-z*Gram.square (transverseKernel ω) F)).sub
      (hz.mul_const (transverseKernel ω 0))).const_mul 4
    rw [zero_mul,sub_zero] at hb
    apply le_of_tendsto_of_tendsto hb hv
    filter_upwards with n
    refine h.cut_bound n tend_double hW hd hk hg hu hw hR hB ?_ hc hs
    let H := fun x y => poly (2*n) x * B x y
    have hc' : Average (takeGrid H) (v n) := by
      apply (ha n).congr
      · intro u w
        dsimp only [H,takeGrid]
        ring
      rfl
    exact (hc'.comp tend_double).congr fun i => (change_grid
      (L:=2*i) (show Odd (2*i+3) from ⟨i+1,by omega⟩) H).symm
  rcases hW.norm.eq_or_lt with hz|hz
  · subst z
    simpa only [zero_mul,sub_zero] using hb {0} (singleton_nonempty _)
  have hh : (t-P/4)/z ≤ bx ω := by
    apply Gram.weight_bound
    intro F hF
    change (t-P/4)/z ≤ Gram.square (transverseKernel ω) F
    rw [div_le_iff₀ hz]
    linarith only [hb F hF]
  rw [div_le_iff₀ hz] at hh
  linarith only [hh]

theorem Pairing.order (h : Pairing U V W R) (hW : Contact W z A) (hd : Price g b D)
    (hk : 0 ≤ K) (hg : 0 ≤ g) (hu : g < 1/2)
    (hw : Minimizer (1/2) K g ω)
    (hR : Tendsto (read W (transverseKernel ω)) atTop (𝓝 t))
    (hI : Sums (takeGrid (fee U V D ω K g)) P) :
    4*(t-z*bx ω) ≤ P :=
  h.covered hW hd hk hg hu hw hR (fun _ => le_rfl) hI

end TorusFee
end FrustratedXXZ
