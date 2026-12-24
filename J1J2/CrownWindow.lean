module

public import J1J2.MomentOrder
public import J1J2.OctContact

@[expose] public section
noncomputable section

open Classical Filter Topology
open scoped ComplexConjugate Matrix

namespace FrustratedXXZ

open XY XY.Square XY.Square.Instrument XY.Square.Switch XY.Square.Momentum Matrix Finset

namespace Crown

open TorusFee TorusFee.Moment Sharp

variable {ω : State} {K g r c d e f x y Q : ℝ}

/-- Squared Fourier transform of the twelve-site cross filter, assigning weight 3/32
to each of the eight outer sites and weight 1/16 to each of the four central sites. -/
def filterW (x y : ℝ) := (1+2*x+y)*(3*x-1)^2/16

theorem weight : Weight filterW := by
  intro L p
  have hl (a : Bool) : -1 ≤ cosP p a := by
    rw [cosP_eq]; exact Real.neg_one_le_cos _
  have hu (a : Bool) : cosP p a ≤ 1 := by
    rw [cosP_eq]; exact Real.cos_le_one _
  have hl' : -1 ≤ gamma p := by unfold gamma; linarith [hl false,hl true]
  have hu' : gamma p ≤ 1 := by unfold gamma; linarith [hu false,hu true]
  have ha : 0 ≤ 1+2*gamma p+nu p := by
    unfold gamma nu
    linarith only [mul_nonneg (by linarith [hl false] : 0 ≤ 1+cosP p false)
      (by linarith [hl true] : 0 ≤ 1+cosP p true)]
  have hb : 1+2*gamma p+nu p ≤ (1+gamma p)^2 := by linarith only [(nu_bounds p).2]
  have hc : (1+gamma p)*(3*gamma p-1) ≤ 4 := by
    linarith only [mul_nonneg (by linarith : 0 ≤ 1-gamma p) (by linarith : 0 ≤ 5+3*gamma p)]
  have hd : -4 ≤ (1+gamma p)*(3*gamma p-1) := by linarith only [sq_nonneg (3*gamma p+1)]
  have ht := mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hd)
  unfold filterW
  constructor
  · exact div_nonneg (mul_nonneg ha (sq_nonneg _)) (by norm_num)
  · linarith only [ht,mul_le_mul_of_nonneg_right hb (sq_nonneg (3*gamma p-1))]

def contactW (v : Cell → ℝ) :=
  (18*walk v 3 0 - 3*walk v 2 0 - 4*walk v 1 0 + walk v 0 0 +
    (9*(walk v 2 (diagStep false)+walk v 2 (diagStep true)) -
     6*(walk v 1 (diagStep false)+walk v 1 (diagStep true)) +
        walk v 0 (diagStep false)+walk v 0 (diagStep true))/2)/16

theorem view {v : Cell → ℝ} (he : ∀ y, v (-y) = v y) (L : ℕ) :
    read filterW v L = contactW (localAverage L v) := by
  have hh (p : Site L) : filterW (gamma p) (nu p)*fejer v p =
      (18*(gamma p^3*fejer v p) - 3*(gamma p^2*fejer v p) -
       4*(gamma p^1*fejer v p) + gamma p^0*fejer v p +
       (9*(toneCos p (diagStep false)*(gamma p^2*fejer v p)+
           toneCos p (diagStep true)*(gamma p^2*fejer v p)) -
        6*(toneCos p (diagStep false)*(gamma p^1*fejer v p)+
           toneCos p (diagStep true)*(gamma p^1*fejer v p)) +
        toneCos p (diagStep false)*(gamma p^0*fejer v p)+
        toneCos p (diagStep true)*(gamma p^0*fejer v p))/2)/16 := by
    rw [filterW,show nu p = (toneCos p (diagStep false)+toneCos p (diagStep true))/2
      by linarith only [diag_cos p]]
    ring
  simp only [TorusFee.read,hh,← sum_div,sum_add_distrib,sum_sub_distrib,← Finset.mul_sum,toneCos,
    spectral_origin he,spectral_walk he,contactW]
  rw [div_eq_iff (volume_pos L).ne']
  ring

theorem limit (h : TI ω) :
    Tendsto (read filterW (transverseKernel ω)) atTop
      (𝓝 (contactW (transverseKernel ω))) := by
  have hc : Continuous contactW := by
    have ht := walk_continuous
    unfold contactW
    exact (((((ht 3 0).const_mul 18).sub ((ht 2 0).const_mul 3)).sub
      ((ht 1 0).const_mul 4)).add (ht 0 0) |>.add
        (((((ht 2 (diagStep false)).add (ht 2 (diagStep true))).const_mul 9).sub
          (((ht 1 (diagStep false)).add (ht 1 (diagStep true))).const_mul 6) |>.add
            (ht 0 (diagStep false)) |>.add (ht 0 (diagStep true))).div_const 2)).div_const 16
  exact (hc.continuousAt.tendsto.comp (localAverage_limit (kernel_le false h))).congr
    fun L => (view (kernel_even (kernel_pos false h)) L).symm

end Crown
end FrustratedXXZ
