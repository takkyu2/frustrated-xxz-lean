module

public import J1J2.FeeBands
public import J1J2.Correlations
public import J1J2.Exchange

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace TorusFee

variable {L n : ℕ} {x y r g K : ℝ} {p : Site L} {ω : State}

open Sharp

def window (f : Cell → ℝ) :=
  (f 0 + 2*axialMean f step + axialMean f diagStep)/4

theorem read_eq {f : Cell → ℝ} (he : ∀ y, f (-y) = f y) (L : ℕ) :
    read square f L = window (localAverage L f) := by
  have hu (p : Site L) : square (gamma p) (nu p) * fejer f p =
      (fejer f p + (toneCos p (step false)*fejer f p + toneCos p (step true)*fejer f p) +
      (toneCos p (diagStep false)*fejer f p + toneCos p (diagStep true)*fejer f p)/2)/4 := by
    rw [← add_mul (toneCos p (diagStep false)),diag_cos,square,
      show gamma p = (toneCos p (step false)+toneCos p (step true))/2 by rfl]
    ring
  have hz : localAverage L f 0 = f 0 := by
    simp only [localAverage,show project L 0 = 0 by simp [project],add_zero,sub_self,block_const]
  simp only [read,hu,← sum_div,sum_add_distrib,toneCos,total_mass he,fejer_words he,
    window,axialMean,hz]
  rw [div_eq_iff (volume_pos L).ne']
  ring

theorem window_limit (hw : TI ω) (hb : Balanced ω) :
    Tendsto (read square (transverseKernel ω)) atTop (𝓝 ((1/4+2*cNN ω+cDiag ω)/4)) := by
  have hc : Continuous window := by unfold window axialMean; fun_prop
  have hm : window (transverseKernel ω) = (1/4+2*cNN ω+cDiag ω)/4 := by
    rw [window,xx_zero hw,← hb.near_eq,cDiag,axialMean,axialMean,axialMean,
      (hb _ (diagonal_ne false).symm).1,(hb _ (diagonal_ne true).symm).1]
    rfl
  rw [← hm]
  refine (hc.continuousAt.tendsto.comp (localAverage_limit (kernel_le false hw))).congr
    (fun L => ?_)
  exact (read_eq (kernel_even (kernel_pos false hw)) L).symm


end TorusFee
end FrustratedXXZ
